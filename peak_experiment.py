"""Reproduce the exact time/peak comparisons and local timing batches."""

import json
import platform
from fractions import Fraction
from itertools import product
from math import gcd, log2
from pathlib import Path
from statistics import median
from time import perf_counter_ns

from basis import D, HALT, T, U, Machine, Site
from basis_experiment import MOVE, ADD, HALF, REVERSE_HALF, DOUBLE_BACK, PARTIAL, CYCLE
from peak_obs import observe_peak, trace
from timed_experiment import chain
from timed_obs import time_series


def straight_line(ratios):
    return Machine([Site(r, i+1 if i+1 < len(ratios) else HALT)
                    for i, r in enumerate(ratios)])


def rearrange(k):
    return (straight_line([U, T, D]*k), straight_line([U]*k + [T]*k + [D]*k))


def worst_case(machine, pole):
    """Enumerate every distinct path for positive inputs of at most 128 bits."""
    sizes = (8, 16, 32, 64, 128)
    records = {}
    count = 0
    for a in range(max(sizes)):
        x = 2**a
        while x.bit_length() <= max(sizes):
            pc, _, cost = machine.run(x, 2000)
            if pc is not HALT:
                raise ArithmeticError(("unexpected cutoff", x))
            length = x.bit_length()
            records[length] = max(records.get(length, 0), cost)
            count += 1
            x *= 3
    maxima = {n: max(v for k, v in records.items() if k <= n) for n in sizes}
    return dict(exponent_pairs=count, maxima=maxima, slope=1/log2(pole))


def tails():
    # Sparse numerator, denominator and analytic positive pole.
    cases = [
        ("move", MOVE, {1: 1}, {0: 2, 1: -1}, 2),
        ("add", ADD, {1: 1}, {0: 2, 4: -1}, 2**(1/4)),
        ("half", HALF, {1: 2, 3: 1}, {0: 4, 6: -1}, 4**(1/6)),
        ("reverse_half", REVERSE_HALF, {1: 6, 2: 2}, {0: 9, 3: -1}, 9**(1/3)),
        ("double_back", DOUBLE_BACK, {2: 2}, {0: 6, 2: -2, 10: -3, 12: 1}, 2**(1/10)),
    ]
    rows = {}
    for name, machine, num, den, pole in cases:
        probs = time_series(machine, 120)
        for n in range(len(probs)):
            value = sum(v * probs[n-j] for j, v in den.items() if j <= n)
            if value != num.get(n, 0):
                raise ArithmeticError((name, n, value))
        rows[name] = dict(pole=pole, worst=worst_case(machine, pole),
                          survival={t: 1-sum(probs[:t+1]) for t in (12, 24, 60, 120)})
    return rows


def moments():
    rows = []
    checks = 0
    for name, program, stride in (("move", MOVE, 1), ("add", ADD, 4)):
        t = 25
        table = observe_peak(program, t).recover()
        for m, w in product((1, 2, 3, 15, 45, 175, 5**27), (-1, 0, 1, 2)):
            actual = table.time_series(m, w)
            expected = [Fraction()] * (t+1)
            if m % 2:
                for a in range((t-1)//stride + 1):
                    expected[1+stride*a] = Fraction(gcd(m, 15**a), 2**(a+1)) * Fraction(3, 2)**(w*a)
            if actual != tuple(expected):
                raise ArithmeticError((name, m, w))
            checks += len(actual)
        for cutoff in (5, 13, 25):
            rows.append(dict(name=name, cutoff=cutoff,
                             sums=[float(sum(table.time_series(w=w)[:cutoff+1])) for w in (0, 1, 2)]))
    return dict(coefficients=checks, partial_moments_0_1_2=rows)


def composition():
    machines = [MOVE, ADD, HALF, REVERSE_HALF, DOUBLE_BACK, PARTIAL, CYCLE, *rearrange(2)]
    t = 9
    tables = [observe_peak(m, t).recover() for m in machines]
    inputs = coeffs = 0
    for i, j in product(range(len(machines)), repeat=2):
        oracle = chain(machines[i], machines[j])
        joined = tables[i].then(tables[j])
        if joined.encode() != observe_peak(oracle, t):
            raise ArithmeticError((i, j))
        for m in (1, 2, 3, 6, 10, 75, 2**13 * 3**11 * 5**10 * 7):
            if joined.time_series(m) != time_series(oracle, t, m):
                raise ArithmeticError((i, j, m))
            coeffs += t+1
        grid = [*range(t+1), t+1, t+37]
        for a, b in product(grid, repeat=2):
            x = 35 * 2**a * 3**b
            direct = trace(oracle, x, t)
            result = joined(a, b)
            if result is None:
                if direct is not None:
                    raise ArithmeticError((i, j, a, b))
            else:
                (c, d), steps, peak = result
                if direct is None or (direct.output, direct.steps, direct.peak) != (
                        35 * 2**c * 3**d, steps, peak*x):
                    raise ArithmeticError((i, j, a, b, result))
            inputs += 1
    return dict(pairs=len(machines)**2, inputs=inputs, w_zero_coefficients=coeffs)


def peak_examples():
    rows = []
    for k in (2, 8, 32, 128):
        peaks = []
        for machine in rearrange(k):
            result = trace(machine, 1, 3*k)
            if (result.output, result.steps) != (1, 3*k):
                raise ArithmeticError(k)
            peaks.append(result.peak)
        if peaks != [3, 3**k]:
            raise ArithmeticError(peaks)
        rows.append(dict(k=k, steps=3*k, peaks=peaks, bits_at_input_1=[x.bit_length() for x in peaks]))
    return rows


def wall_clock():
    batch, repeats = 200, 9
    programs = [("move", MOVE), ("add", ADD)]
    cases = [(name, machine, (2**k+1)*256)
             for k in (2, 64, 256, 512, 1024, 2048, 3072, 4096) for name, machine in programs]
    samples = [[] for _ in cases]
    for _, machine, x in cases:
        for _ in range(100):
            machine.run(x, 33)
    for r in range(repeats):
        for offset in range(len(cases)):
            i = (5*r + offset) % len(cases)
            _, machine, x = cases[i]
            start = perf_counter_ns()
            for _ in range(batch):
                machine.run(x, 33)
            samples[i].append(perf_counter_ns()-start)
    rows = []
    for (name, machine, x), sample in zip(cases, samples):
        result = trace(machine, x, 33)
        rows.append(dict(name=name, input_bits=x.bit_length(), peak_bits=result.peak.bit_length(),
                         steps=result.steps, operand_bits=result.operand_bits,
                         median_ns=median(sample)/batch, batch_ns=sample))
    # Fit each program at the two endpoints. Score only the six interior sizes.
    scores = {}
    for name, _ in programs:
        group = [row for row in rows if row["name"] == name]
        left, right = group[0], group[-1]
        y0, y1 = left["median_ns"], right["median_ns"]
        x0, x1 = left["operand_bits"], right["operand_bits"]
        errors = [[], []]
        for row in group[1:-1]:
            estimate = y0 + (y1-y0)*(row["operand_bits"]-x0)/(x1-x0)
            for err, predicted in zip(errors, ((y0+y1)/2, estimate)):
                err.append(abs(predicted - row["median_ns"]))
        scores[name] = dict(constant_mae_ns=sum(errors[0])/6, linear_mae_ns=sum(errors[1])/6)
    return dict(python=platform.python_version(), system=platform.system(), arch=platform.machine(),
                batch=batch, repeats=repeats, scores=scores, rows=rows)


if __name__ == "__main__":
    report = dict(tails=tails(), moments=moments(), comparison=composition(),
                  example=peak_examples(), wall_clock=wall_clock())
    output = json.dumps(report, indent=2, default=str)
    Path(__file__).with_name("peak_results.json").write_text(output + "\n", encoding="utf-8")
    print(output)
