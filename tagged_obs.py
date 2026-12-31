"""Recover a bounded two-counter partial map from one tagged Dirichlet series."""

from dataclasses import dataclass
from fractions import Fraction
from math import gcd

from basis import HALT


def moduli(t):
    """Only 1 and separate powers of 2 and 3 are needed."""
    if t < 0:
        raise ValueError("Negative horizon")
    return (1,) + tuple(p**k for p in (2, 3) for k in range(1, 2*t+1))


def tagged_input(t):
    """Distribution of X * 5**min(v2(X), t+1) in the signed U_d basis."""
    initial = {}
    for a in range(t+1):
        initial[0, 10**a] = Fraction(1, 2**a)
        initial[0, 2 * 10**a] = -Fraction(1, 2**(a+1))
    initial[0, 10**(t+1)] = Fraction(1, 2**(t+1))
    return initial


def observe(machine, t):
    """Return C[5**i * n] for the halted subdistribution at horizon t."""
    ns = moduli(t)
    weights = machine.observe(t, tagged_input(t))
    stopped = [(d, w) for (pc, d), w in weights.items() if pc is HALT]
    indices = (5**i * n for i in range(t+2) for n in ns)
    return {m: sum((w * gcd(d, m) for d, w in stopped), Fraction()) for m in indices}


def _bin_mass(p, exponent, cap):
    """At the cap include the whole geometric tail."""
    if exponent == cap:
        return Fraction(1, p**cap)
    return Fraction(p-1, p**(exponent+1))


def decode_column(t, n, coefficients):
    """Recover the event at each representative from its tagged coefficients."""
    # tails[i] is the joint density of input v2 >= i and the output event.
    tails = [Fraction(coefficients[n], n)]
    for i in range(1, t+2):
        delta = coefficients[5**i*n] - coefficients[5**(i-1)*n]
        tails.append(Fraction(delta, n * 4 * 5**(i-1)))
    column = []
    for a in range(t+1):
        x = (tails[a] - tails[a+1]) * 2**(a+1)
        if not 0 <= x <= 1:
            raise ValueError("Invalid conditional probability")
        bits = []
        for _ in range(t):
            x *= 3
            bit = int(x >= 2)
            x -= 2 * bit
            if not 0 <= x <= 1:
                raise ValueError("Inconsistent ternary digit")
            bits.append(bit)
        # The residual is conditional on v3 >= t. For a threshold on the
        # output exponent, the smallest output in that tail occurs at t.
        bits.append(int(x == 1))
        column.append(bits)
    return column


@dataclass(frozen=True)
class PartialMap:
    """At or above the last row/column, carry the excess through unchanged."""

    t: int
    rows: tuple[tuple[tuple[int, int] | None, ...], ...]

    def __call__(self, a, b):
        if a < 0 or b < 0:
            raise ValueError("Negative exponent")
        i, j = min(a, self.t), min(b, self.t)
        cell = self.rows[i][j]
        if cell is None:
            return None
        return cell[0] + a-i, cell[1] + b-j

    def then(self, other):
        """Each stage keeps its own deadline. A missed deadline propagates."""
        def compose(a, b):
            middle = self(a, b)
            return None if middle is None else other(*middle)

        t = self.t + other.t
        rows = tuple(tuple(compose(a, b) for b in range(t+1)) for a in range(t+1))
        return PartialMap(t, rows)

    def encode(self):
        """Evaluate the signature directly from a partial map, with no program."""
        t = self.t
        # Split the last a-row once more to cover the largest tag exponent.
        ns = moduli(t)
        groups = [[Fraction(0) for _ in ns] for _ in range(t+2)]
        for a, group in enumerate(groups):
            for b in range(t+1):
                cell = self(a, b)
                if cell is None:
                    continue
                mass = _bin_mass(2, a, t+1) * _bin_mass(3, b, t)
                group[0] += mass
                for side, (p, tail) in enumerate(((2, a > t), (3, b == t))):
                    for k in range(1, 2*t+1):
                        if cell[side] >= k or tail:
                            group[side*2*t+k] += mass * p**min(cell[side], k)
        result = {}
        for n, values in zip(ns, zip(*groups)):
            total = result[n] = sum(values)
            tail = total
            for i in range(1, t+2):
                tail -= values[i-1]
                total += 4 * 5**(i-1) * tail
                result[5**i * n] = total
        return result


def decode(t, coefficients):
    """Input consists solely of the horizon and exact Dirichlet coefficients."""
    columns = {n: decode_column(t, n, coefficients) for n in moduli(t)}

    def value(a, b):
        if not columns[1][a][b]:
            return None
        return tuple(sum(columns[p**k][a][b] for k in range(1, 2*t+1))
                     for p in (2, 3))

    return PartialMap(t, tuple(tuple(value(a, b) for b in range(t+1)) for a in range(t+1)))
