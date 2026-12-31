"""Exact checks and large-input cost projections for BOUNDARY.md."""

import json
from fractions import Fraction
from math import log2
from pathlib import Path

from basis import HALT, U, T, D
from boundary_obs import (LINEAR, QUADRATIC, EXPONENTIAL, linear_cost,
                          quadratic_cost, exponential_cost)
from timed_obs import time_series


CASES = {
    "linear": (LINEAR, linear_cost),
    "quadratic": (QUADRATIC, quadratic_cost),
    "exponential": (EXPONENTIAL, lambda a, b: exponential_cost(a, b)[0]),
}


def run_counters(program, a, b, limit):
    """Execute each primitive on two exponents instead of a large integer."""
    pc = 0
    for t in range(1, limit+1):
        site = program.sites[pc]
        success = True
        if site.ratio == U:
            a += 1
        elif site.ratio == T:
            success = a > 0
            if success:
                a -= 1
                b += 1
        elif site.ratio == D:
            success = b > 0
            if success:
                b -= 1
        else:
            raise ValueError(site)
        pc = site.yes if success else site.no
        if pc is HALT:
            return a, b, t
    raise ArithmeticError("Counter execution exceeded the predicted cost")


def compare(name, horizon=128):
    program, cost = CASES[name]
    integers = counters = 0
    for a in range(17):
        for b in range(4):
            t = cost(a, b)
            if t <= 12000:
                for u in (1, 35):
                    result = program.run(2**a * 3**b * u, t+1)
                    if result != (HALT, u, t):
                        raise ArithmeticError((name, a, b, result, t))
                    integers += 1
            if t <= 250000 or (a == 8 and b == 0):
                if run_counters(program, a, b, t) != (0, 0, t):
                    raise ArithmeticError((name, a, b, t))
                counters += 1

    # Each execution must consume all a+b tokens. No larger index can halt
    # in the observation window. The cost always splits as f(a) + b.
    expected = [Fraction()] * (horizon+1)
    for a in range(horizon+1):
        start = cost(a, 0)
        for b in range(horizon-start+1):
            expected[start+b] += Fraction(1, 2**a * 3**(b+1))
    actual = time_series(program, horizon)
    if tuple(expected) != actual:
        raise ArithmeticError(("first arrivals", name))
    return dict(sites=len(program.sites), direct_integer=integers, direct_counter=counters,
                first_arrival_coefficients=len(actual),
                survival={t: 1-sum(actual[:t+1]) for t in (16, 32, 64, 128)})


def worst(name):
    # Maximize over b exactly at every a. All three costs increase by one per b.
    cost = CASES[name][1]
    rows = []
    for length in (5, 9, 16, 17, 32, 33, 64, 65, 128, 129, 256, 257):
        b = 0
        while 3**(b+1) < 2**length:
            b += 1
        candidates = []
        for a in range(length):
            while 3**b >= 2**(length-a):
                b -= 1
            candidates.append((cost(a, b), a, b))
        steps, a, b = max(candidates)
        rows.append(dict(bits=length, steps=steps, a=a, b=b,
                         steps_per_bit_squared=steps/length**2,
                         log2_steps_per_bit=log2(steps)/length))
    return rows


def exceptional():
    records = []
    for k in range(1, 9):
        a = 2**k
        steps, n = exponential_cost(a)
        if n != 5**a:
            raise ArithmeticError((a, n))
        # Independent closed sum of all successful and failed scans.
        closed = 7*a + 9 + 5*n
        for j in range(k):
            d, u = 2**j, 2**(k-j-1)
            x, y, z = u*5**d, u*9**d, u*5**(2*d)
            closed += Fraction(x + 9*y + 34*z, 4) + 6*d + 6
        if closed != steps:
            raise ArithmeticError((k, closed, steps))
        remainder = Fraction(steps) - Fraction(27, 2) * n
        records.append(dict(a=a, steps=steps, before_erase=n,
                            normalized=steps/n,
                            scaled_remainder=float(remainder / 3**a)))
    return records


if __name__ == "__main__":
    report = dict(checks={name: compare(name) for name in CASES},
                  worst_cost_model={name: worst(name) for name in CASES},
                  powers_of_two=exceptional())
    output = json.dumps(report, indent=2, default=str)
    Path(__file__).with_name("boundary_results.json").write_text(output + "\n", encoding="utf-8")
    print(output)
