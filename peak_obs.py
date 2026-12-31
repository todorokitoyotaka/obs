"""Relative peak of the machine integer, including the initial and final values."""

from dataclasses import dataclass
from fractions import Fraction

from basis import HALT
from tagged_obs import decode_column
from timed_obs import Signature, TimedMap, encode_bits, observe_time


@dataclass(frozen=True)
class Trace:
    output: int
    steps: int
    peak: int
    operand_bits: int


def trace(machine, x, limit):
    """Measure the register, excluding the external tag and interpreter temporaries."""
    if x < 1 or limit < 0:
        raise ValueError("Expected positive input and nonnegative horizon")
    peak = x
    pc = work = 0
    for step in range(1, limit+1):
        work += x.bit_length()
        site = machine.sites[pc]
        a, b = site.ratio
        if x % b:
            pc = site.no
        else:
            x = x // b * a
            pc = site.yes
            peak = max(peak, x)
        if pc is HALT:
            return Trace(x, step, peak, work)
    return None


def _grid(t, func):
    return tuple(tuple(func(a, b) for b in range(t+1)) for a in range(t+1))


def _factor(x, p):
    exponent = 0
    while x % p == 0:
        exponent += 1
        x //= p
    return exponent, x


def _ratio(i, j):
    return Fraction(2)**i * Fraction(3)**j


def _peak_bits(peaks):
    t = len(peaks)-1

    def biased(a, b, p):
        m = peaks[a][b]
        if m is None:
            return 0
        return t + _factor(m.numerator, p)[0] - _factor(m.denominator, p)[0]

    return tuple(encode_bits(_grid(t, lambda a, b: biased(a, b, p)), (2*t).bit_length())
                 for p in (2, 3))


@dataclass(frozen=True)
class PeakSignature:
    timing: Signature
    peak_bits: tuple

    def recover(self):
        t = self.timing.limit
        timed = self.timing.recover()
        decoded = [[decode_column(t, 1, col) for col in side] for side in self.peak_bits]

        def peak(a, b):
            if timed(a, b) is None:
                return None
            i, j = (sum(col[a][b] << k for k, col in enumerate(side)) - t
                    for side in decoded)
            return _ratio(i, j)

        return PeakMap(timed, _grid(t, peak))


def observe_peak(machine, limit):
    """Obtain output and time symbolically, peak events by capped representatives."""
    timing = observe_time(machine, limit)

    def peak(a, b):
        x = 2**a * 3**b
        result = trace(machine, x, limit)
        return None if result is None else Fraction(result.peak, x)

    return PeakSignature(timing, _peak_bits(_grid(limit, peak)))


@dataclass(frozen=True)
class PeakMap:
    timing: TimedMap
    peaks: tuple

    def __call__(self, a, b):
        result = self.timing(a, b)
        if result is None:
            return None
        t = self.timing.outputs.t
        return (*result, self.peaks[min(a, t)][min(b, t)])

    def then(self, other, limit=None):
        timed = self.timing.then(other.timing, limit)

        def peak(a, b):
            if timed(a, b) is None:
                return None
            (c, d), _, first = self(a, b)
            _, _, second = other(c, d)
            return max(first, _ratio(c-a, d-b) * second)

        return PeakMap(timed, _grid(timed.outputs.t, peak))

    def encode(self):
        return PeakSignature(self.timing.encode(), _peak_bits(self.peaks))

    def time_series(self, m=1, w=0):
        """For a Dirichlet index m, weight each first arrival by (peak/input)**w."""
        if m < 1 or not isinstance(w, int):
            raise ValueError("Expected positive modulus and integer moment")
        k, rest = _factor(m, 2)
        j, rest = _factor(rest, 3)
        i, _ = _factor(rest, 5)
        t = self.timing.outputs.t
        coeff = [Fraction()] * (t+1)
        # Split the a-tail through the largest tag query. The remaining
        # excess in either coordinate follows the original geometric law.
        cap = max(t, i)
        for a in range(cap+1):
            for b in range(t+1):
                result = self(a, b)
                if result is None:
                    continue
                (c, d), step, peak = result
                if (a < cap and c < k) or (b < t and d < j):
                    continue
                pa = Fraction(1, 2**a) if a == cap else Fraction(1, 2**(a+1))
                pb = Fraction(1, 3**b) if b == t else Fraction(2, 3**(b+1))
                factor = 2**min(k, c) * 3**min(j, d) * 5**min(i, a)
                coeff[step] += pa * pb * factor * peak**w
        return tuple(coeff)
