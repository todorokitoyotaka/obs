"""Exact finite-time Obs of an ordered FRACTRAN program on positive integers."""

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from math import gcd, lcm

from residue import _prime_divisors


def _valuation(x, p):
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


@dataclass(frozen=True)
class Band:
    """Current exponent lies in [lo, hi), with None meaning infinity."""

    lo: int = 0
    hi: int | None = None

    def shift(self, delta):
        return Band(self.lo + delta, None if self.hi is None else self.hi + delta)

    def factor(self, p):
        """Coefficients of (1-t) sum_k p^k Pr(v in band, v>=k) t^k."""
        tail = Fraction(0) if self.hi is None else Fraction(1, p**self.hi)
        end = self.lo if self.hi is None else self.hi
        prev = Fraction(0)
        result = {}
        for k in range(end + 1):
            current = p**k * (Fraction(1, p**max(self.lo, k)) - tail)
            if current != prev:
                result[p**k] = current - prev
            prev = current
        return result


def _split(box, delta):
    """Partition by a conjunction of denominator tests, with disjoint failures."""
    passed = list(box)
    for i, change in enumerate(delta):
        band = passed[i]
        cutoff = -change
        if band.lo >= cutoff:
            continue
        if band.hi is not None and band.hi <= cutoff:
            yield False, tuple(passed)
            return
        passed[i] = Band(band.lo, cutoff)
        yield False, tuple(passed)
        passed[i] = Band(cutoff, band.hi)
    yield True, tuple(b.shift(d) for b, d in zip(passed, delta))


class Fractran:
    def __init__(self, ratios, *, ambient_primes=()):
        self.rules = tuple(Fraction(a, b) for a, b in ratios)
        if any(r <= 0 for r in self.rules):
            raise ValueError("FRACTRAN needs positive fractions")
        used = {p for r in self.rules for x in (r.numerator, r.denominator)
                for p in _prime_divisors(x)}
        self.primes = sorted(used.union(ambient_primes))
        self.changes = [tuple(_valuation(r.numerator, p) - _valuation(r.denominator, p)
                              for p in self.primes) for r in self.rules]

    def run(self, x, steps):
        if x < 1 or steps < 0:
            raise ValueError("Expected a positive state and nonnegative step count")
        for _ in range(steps):
            for r in self.rules:
                if x % r.denominator == 0:
                    x = x // r.denominator * r.numerator
                    break
            else:
                break
        return x

    def push(self, weights):
        """Act on a finite signed combination of uniform multiples U_d."""
        pending = weights
        output = defaultdict(Fraction)
        for rule in self.rules:
            a, b = rule.numerator, rule.denominator
            failed = defaultdict(Fraction)
            for d, weight in pending.items():
                if not weight:
                    continue
                g = gcd(d, b)
                part = weight * Fraction(g, b)
                output[a * (d // g)] += part
                failed[d] += weight
                failed[d * (b // g)] -= part
            pending = failed
        for d, weight in pending.items():
            output[d] += weight
        return {d: w for d, w in output.items() if w}

    def pull(self, n):
        """Return the finite input coefficient queries for one output coefficient."""
        if n < 1:
            raise ValueError("Expected positive modulus")
        # pending represents inputs that have failed all earlier divisibility tests.
        pending = {1: 1}
        result = defaultdict(Fraction)
        for r in self.rules:
            target = r.denominator * (n // gcd(r.numerator, n))
            failed = defaultdict(int)
            for d, sign in pending.items():
                q = lcm(d, target)
                result[q] += Fraction(sign * n, q)
                failed[d] += sign
                failed[lcm(d, r.denominator)] -= sign
            pending = {d: sign for d, sign in failed.items() if sign}
        for d, sign in pending.items():
            q = lcm(d, n)
            result[q] += Fraction(sign * n, q)
        return {q: weight for q, weight in result.items() if weight}

    def advance(self, boxes):
        # A box carries mass equal to weight times ordinary density in that box.
        # Push multiplication by r through the geometric exponent densities.
        output = defaultdict(Fraction)
        pending = boxes
        for r, delta in zip(self.rules, self.changes):
            failed = defaultdict(Fraction)
            for box, weight in pending.items():
                for matched, part in _split(box, delta):
                    if matched:
                        output[part] += weight * r
                    else:
                        failed[part] += weight
            pending = failed
        for box, weight in pending.items():
            output[box] += weight  # halt is absorbing
        return dict(output)

    def distribution(self, steps):
        if steps < 0:
            raise ValueError("Negative step count")
        boxes = {(Band(),) * len(self.primes): Fraction(1)}
        for _ in range(steps):
            boxes = self.advance(boxes)
        return boxes

    def correction(self, boxes):
        """Return finite c with Obs(s) = zeta(s) * sum_d c[d] d^(-s)."""
        result = defaultdict(Fraction)
        for box, weight in boxes.items():
            terms = {1: weight}
            for p, band in zip(self.primes, box):
                local = band.factor(p)
                terms = {a*b: u*v for a, u in terms.items() for b, v in local.items()}
            for d, c in terms.items():
                result[d] += c
        return {d: c for d, c in sorted(result.items()) if c}


def coefficient(correction, n):
    if n < 1:
        raise ValueError("Expected positive modulus")
    return sum((c for d, c in correction.items() if n % d == 0), Fraction(0))


def _primes(keys):
    return sorted({p for d in keys for p in _prime_divisors(d)})


def _phi(d, primes):
    result = d
    for p in primes:
        if d % p == 0:
            result -= result // p
    return result


def to_correction(weights):
    """c_m = phi(m) times the sum of w_d over multiples d of m."""
    sums = defaultdict(Fraction)
    primes = _primes(weights)
    for d, w in weights.items():
        factors = [1]
        for p in primes:
            if d % p == 0:
                factors = [v * p**k for v in factors for k in range(_valuation(d, p) + 1)]
        for m in factors:
            sums[m] += w
    return {m: s * _phi(m, primes) for m, s in sorted(sums.items()) if s}


def from_correction(terms):
    """Invert the sum over multiples by one finite difference per prime."""
    primes = _primes(terms)
    values = {m: Fraction(c, _phi(m, primes)) for m, c in terms.items()}
    for p in primes:
        updated = defaultdict(Fraction, values)
        for m, value in values.items():
            if m % p == 0:
                updated[m // p] -= value
        values = updated
    return {d: w for d, w in values.items() if w}


def evolve(terms, program, steps=1):
    """Advance an entire finite correction with another FRACTRAN program."""
    if steps < 0:
        raise ValueError("Negative step count")
    weights = from_correction(terms)
    for _ in range(steps):
        weights = program.push(weights)
    return to_correction(weights)
