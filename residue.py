"""Unary arithmetic SKI with floor division and exact changes of modulus."""

from dataclasses import dataclass
from fractions import Fraction
from functools import cache, cached_property
from math import lcm, prod
from typing import Callable

from arithmetic import compile_expression, interpret
from local_obs import Local, divisors, prime_powers
from ski import Term


def _prime_divisors(n):
    p = 2
    while p * p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        yield n


@dataclass(frozen=True)
class ResidueMap:
    """Branch r stores q -> f(D*q+r) mod n, where D = len(branches)."""

    n: int
    branches: tuple[Local, ...]

    @classmethod
    def sample(cls, fn, n, width):
        """Requires integer polynomial restrictions on the supplied residue classes."""
        if n < 1 or width < 1:
            raise ValueError("Expected a positive modulus and branch count")
        if n == 1:
            return cls(1, (Local(1, ()),))
        return cls(n, tuple(Local.sample(n, lambda q: fn(width*q + r))
                            for r in range(width)))

    def __call__(self, x):
        q, r = divmod(x, len(self.branches))
        return self.branches[r](q)

    def is_period(self, shift):
        # On each branch the difference is polynomial in q, even across a carry.
        width = len(self.branches)
        for r, branch in enumerate(self.branches):
            carry, target = divmod(r + shift, width)
            other = self.branches[target]
            for q in range(len(divisors(self.n))):
                if branch(q) != other(q + carry):
                    return False
        return True

    @cached_property
    def period(self):
        """Smallest input modulus determining the output modulo n."""
        period = len(self.branches) * self.n
        for p in _prime_divisors(period):
            while period % p == 0 and self.is_period(period // p):
                period //= p
        return period

    def compose(self, inner):
        if inner.n % self.period:
            raise ValueError(f"Need the inner output modulo a multiple of {self.period}")
        width = len(self.branches) * len(inner.branches)
        return ResidueMap.sample(lambda x: self(inner(x)), self.n, width)

    def coefficient(self):
        """n times the zero density in one full period."""
        return Fraction(sum(b.zeros() for b in self.branches), len(self.branches))


@dataclass(frozen=True)
class ResidueProgram:
    term: Term
    width: int
    evaluate: Callable[[int], int]

    def observe(self, n):
        return ResidueMap.sample(self.evaluate, n, self.width)

    def coefficients(self, limit):
        """Combine prime powers inside each branch before averaging."""
        @cache
        def counts(q):
            return tuple(sum(self.evaluate(self.width*i + r) % q == 0 for i in range(q))
                         for r in range(self.width))

        for n in range(1, limit + 1):
            factors = [counts(q) for q in prime_powers(n)]
            yield Fraction(sum(prod(v[r] for v in factors) for r in range(self.width)),
                           self.width)


def compile_residue(fn):
    term, arity, divisions = compile_expression(fn, allow_division=True)
    if arity != 1:
        raise ValueError("Expected one input")
    # Two interpretations of the same closed term: values and sufficient widths.
    code = interpret(term)
    value = code(lambda a: lambda b: lambda c: a*b - c)(1)
    width = code(lambda a: lambda b: lambda c: lcm(a, b, c))(1)
    for d in divisions:
        value = value(lambda x, d=d: x // d)
        width = width(lambda w, d=d: w*d)
    return ResidueProgram(term, width(1), value)


def chain(n, *programs):
    """Programs are supplied in execution order, precision flows backwards."""
    if not programs:
        return ResidueMap.sample(lambda x: x, n, 1)
    result = programs[-1].observe(n)
    for program in reversed(programs[:-1]):
        result = result.compose(program.observe(result.period))
    return result
