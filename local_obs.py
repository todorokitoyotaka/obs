"""Exact unary polynomial functions on Z/nZ, represented by forward differences."""

from dataclasses import dataclass
from functools import cache
from math import comb, gcd, prod


@cache
def divisors(n):
    """gcd(n,k!) for 0 <= k < the first index with n dividing k!."""
    if n < 1:
        raise ValueError("Expected positive modulus")
    values = []
    g = 1
    while g != n:
        values.append(g)
        g = gcd(n, g * len(values))
    return tuple(values)


@dataclass(frozen=True)
class Local:
    n: int
    digits: tuple[int, ...]

    @classmethod
    def sample(cls, n, fn):
        """Requires an integer polynomial function. Inspect only the initial segment."""
        factors = divisors(n)
        row = [fn(i) % n for i in range(len(factors))]
        digits = []
        for g in factors:
            digit, rem = divmod(row[0], g)
            if rem:
                raise ValueError("Incompatible polynomial difference")
            digits.append(digit)
            row = [(b - a) % n for a, b in zip(row, row[1:])]
        return cls(n, tuple(digits))

    def __call__(self, x):
        x %= self.n
        return sum(d * g * comb(x, k)
                   for k, (d, g) in enumerate(zip(self.digits, divisors(self.n)))
                   if k <= x and d) % self.n

    def compose(self, inner):
        if self.n != inner.n:
            raise ValueError("Composition requires the same modulus")
        return Local.sample(self.n, lambda x: self(inner(x)))

    def iterate(self, times):
        """Return the map after times applications, by repeated squaring."""
        if times < 0:
            raise ValueError("Expected a nonnegative iteration count")
        out, step = Local.sample(self.n, lambda x: x), self
        while times:
            if times & 1:
                out = step.compose(out)
            times >>= 1
            if times:
                step = step.compose(step)
        return out

    def pack(self):
        code = 0
        for digit, g in zip(self.digits, divisors(self.n)):
            code = code * (self.n // g) + digit
        return code

    @classmethod
    def unpack(cls, n, code):
        digits = []
        for g in reversed(divisors(n)):
            code, digit = divmod(code, n // g)
            digits.append(digit)
        if code:
            raise ValueError("Code outside the range of polynomial functions")
        return cls(n, tuple(reversed(digits)))

    def zeros(self):
        return sum(self(x) == 0 for x in range(self.n))

    def bits(self):
        """Fixed-width bit count after mixed-radix packing."""
        return (prod(self.n // g for g in divisors(self.n)) - 1).bit_length()


def prime_powers(n):
    if n < 1:
        raise ValueError("Expected positive modulus")
    p = 2
    while p * p <= n:
        q = 1
        while n % p == 0:
            n //= p
            q *= p
        if q > 1:
            yield q
        p += 1
    if n > 1:
        yield n


def coefficients(program, limit):
    """a_n = number of inputs with value 0 mod n, via prime power factors."""
    if program.arity != 1:
        raise ValueError("Expected a unary polynomial")

    @cache
    def roots(q):
        return Local.sample(q, program.bind(q)).zeros()

    return [prod(roots(q) for q in prime_powers(n)) for n in range(1, limit + 1)]
