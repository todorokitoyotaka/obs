"""A labelled three-ratio machine and its exact, label-indexed Obs."""

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from math import gcd, lcm

from fractran import to_correction


U, T, D = (2, 1), (3, 2), (1, 3)
HALT = None


@dataclass(frozen=True)
class Site:
    ratio: tuple[int, int]
    yes: int | None
    no: int | None = HALT


@dataclass(frozen=True)
class Inc:
    register: int
    next: int | None


@dataclass(frozen=True)
class Dec:
    register: int
    positive: int | None
    zero: int | None


def _merge(terms):
    return {key: value for key, value in terms.items() if value}


class Machine:
    """Entry is site 0. A failed division leaves the integer intact."""

    def __init__(self, sites):
        self.sites = tuple(sites)
        if not self.sites:
            raise ValueError("Missing entry site")
        for s in self.sites:
            if s.ratio not in (U, T, D):
                raise ValueError("Unknown primitive")
            for target in (s.yes, s.no):
                if target is not HALT and target not in range(len(self.sites)):
                    raise ValueError("Unknown destination")

    def run(self, x, steps):
        """Return final label, integer, and number of executed sites."""
        if x < 1 or steps < 0:
            raise ValueError("Expected positive state and nonnegative budget")
        pc = 0
        for t in range(steps):
            if pc is HALT:
                return pc, x, t
            s = self.sites[pc]
            a, b = s.ratio
            if x % b:
                pc = s.no
            else:
                x = x // b * a
                pc = s.yes
        return pc, x, steps

    def push(self, weights):
        """Push signed weights indexed by (label, multiple d) one step."""
        result = defaultdict(Fraction)
        for (pc, d), weight in weights.items():
            if pc is HALT:
                result[pc, d] += weight
                continue
            s = self.sites[pc]
            a, b = s.ratio
            g = gcd(b, d)
            part = weight * Fraction(g, b)
            result[s.yes, a * (d // g)] += part
            if g != b:
                result[s.no, d] += weight
                result[s.no, d * (b // g)] -= part
        return _merge(result)

    def pull(self, queries):
        """Pull a linear combination of joint A[pc,n] back one step."""
        result = defaultdict(Fraction)
        for (dest, n), weight in queries.items():
            if n < 1:
                raise ValueError("Expected positive modulus")
            if dest is HALT:
                result[HALT, n] += weight
            for pc, s in enumerate(self.sites):
                a, b = s.ratio
                if s.yes == dest:
                    q = b * (n // gcd(a, n))
                    result[pc, q] += weight * Fraction(n, q)
                if s.no == dest and n % b:
                    q = lcm(n, b)
                    result[pc, n] += weight
                    result[pc, q] -= weight * Fraction(n, q)
        return _merge(result)

    def observe(self, steps, weights=None):
        if steps < 0:
            raise ValueError("Negative step count")
        if weights is None:
            weights = {(0, 1): Fraction(1)}
        for _ in range(steps):
            weights = self.push(weights)
        return weights


def corrections(weights):
    """Group by label and convert to the finite Dirichlet corrections."""
    groups = defaultdict(dict)
    for (pc, d), w in weights.items():
        groups[pc][d] = w
    return {pc: to_correction(group) for pc, group in groups.items()}


def compile_counters(code):
    """Lower two-counter instructions to one or two sites per instruction."""
    code = tuple(code)
    entry = {HALT: HALT}
    size = 0
    for i, op in enumerate(code):
        if not isinstance(op, (Inc, Dec)) or op.register not in (0, 1):
            raise ValueError("Expected Inc or Dec on register 0 or 1")
        entry[i] = size
        if isinstance(op, Inc):
            size += (1, 2)[op.register]
        else:
            size += (2, 1)[op.register]

    sites = []
    for op in code:
        second = len(sites) + 1
        if isinstance(op, Inc):
            if op.register == 0:
                sites.append(Site(U, entry[op.next]))
            else:
                sites.extend([Site(U, second), Site(T, entry[op.next])])
        elif op.register == 0:
            sites.extend([Site(T, second, entry[op.zero]), Site(D, entry[op.positive])])
        else:
            sites.append(Site(D, entry[op.positive], entry[op.zero]))
    return Machine(sites)
