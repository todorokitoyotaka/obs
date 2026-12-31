"""Joint first-halt and output observations for the three-ratio machine."""

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from math import gcd

from basis import HALT
from tagged_obs import PartialMap, decode, decode_column, moduli, tagged_input


def arrivals(machine, limit, tag_cap=None):
    """Yield (step, signed U_d weights) for each first arrival at HALT."""
    if limit < 0:
        raise ValueError("Negative horizon")
    if tag_cap is None:
        tag_cap = limit + 1
    if tag_cap < 1:
        raise ValueError("Expected a positive tag cap")
    active = tagged_input(tag_cap - 1)
    for t in range(1, limit + 1):
        current = machine.push(active)
        active = {}
        stopped = {}
        for (pc, d), w in current.items():
            if pc is HALT:
                stopped[d] = w
            else:
                active[pc, d] = w
        if stopped:
            yield t, stopped
        if not active:
            break


def _coefficient(weights, m):
    return sum((w * gcd(d, m) for d, w in weights.items()), Fraction())


def time_series(machine, limit, m=1):
    """Coefficients of z^0 through z^limit for one Dirichlet index m."""
    if m < 1:
        raise ValueError("Expected a positive modulus")
    cap, n = 0, m
    while n % 5 == 0:
        cap, n = cap + 1, n // 5
    values = [Fraction()] * (limit+1)
    for t, weights in arrivals(machine, limit, max(1, cap)):
        values[t] = _coefficient(weights, m)
    return tuple(values)


@dataclass(frozen=True)
class Signature:
    limit: int
    outputs: dict
    time_bits: tuple[dict, ...]

    def recover(self):
        t = self.limit
        outputs = decode(t, self.outputs)
        bits = [decode_column(t, 1, c) for c in self.time_bits]
        steps = tuple(tuple(sum(col[a][b] << j for j, col in enumerate(bits))
                            for b in range(t+1)) for a in range(t+1))
        for a, row in enumerate(steps):
            for b, cost in enumerate(row):
                if cost > t or (cost == 0) != (outputs(a, b) is None):
                    raise ValueError("Inconsistent time and output observations")
        return TimedMap(outputs, steps)


def observe_time(machine, limit):
    """Aggregate first arrivals into a deadline signature and binary time masks."""
    ns = moduli(limit)
    tags = tuple(5**i for i in range(limit+2))
    stopped = defaultdict(Fraction)
    bits = tuple(dict.fromkeys(tags, Fraction()) for _ in range(limit.bit_length()))
    for t, weights in arrivals(machine, limit):
        for d, w in weights.items():
            stopped[d] += w
        for m in tags:
            c = _coefficient(weights, m)
            for j, column in enumerate(bits):
                if t & (1 << j):
                    column[m] += c
    outputs = {m*n: _coefficient(stopped, m*n) for m in tags for n in ns}
    return Signature(limit, outputs, bits)


@dataclass(frozen=True)
class TimedMap:
    """Recovered table, with zero cost reserved for a missed deadline."""
    outputs: PartialMap
    steps: tuple[tuple[int, ...], ...]

    def __call__(self, a, b):
        value = self.outputs(a, b)
        if value is None:
            return None
        t = self.outputs.t
        return value, self.steps[min(a, t)][min(b, t)]

    def then(self, other, limit=None):
        """Sequential execution under one shared limit, with free handoff."""
        available = min(self.outputs.t, other.outputs.t)
        if limit is None:
            limit = available
        if not 0 <= limit <= available:
            raise ValueError("Both signatures must cover the shared horizon")
        rows, times = [], []
        for a in range(limit+1):
            row, costs = [], []
            for b in range(limit+1):
                first = self(a, b)
                second = None if first is None else other(*first[0])
                if second is None or first[1]+second[1] > limit:
                    row.append(None)
                    costs.append(0)
                else:
                    row.append(second[0])
                    costs.append(first[1]+second[1])
            rows.append(tuple(row))
            times.append(tuple(costs))
        return TimedMap(PartialMap(limit, tuple(rows)), tuple(times))

    def encode(self):
        """Regenerate the time signature without access to either machine."""
        t = self.outputs.t
        return Signature(t, self.outputs.encode(), encode_bits(self.steps, t.bit_length()))


def encode_bits(rows, width):
    """Encode a nonnegative integer per capped input bin with tagged bit events."""
    t = len(rows) - 1
    bits = []
    for j in range(width):
        # Condition on each first-exponent bin, then form the tag tails.
        masses = []
        for a, row in enumerate(rows):
            mass = Fraction()
            for b, cost in enumerate(row):
                if cost & (1 << j):
                    mass += Fraction(2, 3**(b+1)) if b < t else Fraction(1, 3**t)
            masses.append(mass / 2**(a+1))
        # At a >= t, the event is constant. The first half of this bin is
        # a=t and the second half is a>=t+1.
        masses.append(masses[-1])
        tail = sum(masses)
        col = {1: tail}
        for i in range(1, t+2):
            tail -= masses[i-1]
            col[5**i] = col[5**(i-1)] + 4 * 5**(i-1) * tail
        bits.append(col)
    return tuple(bits)
