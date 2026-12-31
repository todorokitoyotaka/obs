"""Finite experiments for TAGGED.md, using exact rational arithmetic."""

import json
from fractions import Fraction
from itertools import product
from math import gcd
from pathlib import Path

from basis import D, HALT, T, U, Dec, Inc, Machine, Site, compile_counters
from basis_experiment import ADD, CYCLE, DOUBLE_BACK, HALF, MOVE, PARTIAL, REVERSE_HALF
from tagged_obs import decode, observe, tagged_input


def collision(on_origin):
    """On {0,1}^2 output (flag,0). Else use identical code for both flags."""
    origin, rest = (6, HALT) if on_origin else (HALT, 6)
    return compile_counters([
        Dec(0, 1, 2), Dec(0, HALT, 3),
        Dec(1, 4, origin), Dec(1, 5, rest),
        Dec(1, HALT, rest), Dec(1, HALT, rest), Inc(0, HALT),
    ])


def check_collision():
    left, right = collision(True), collision(False)
    t = 6
    # Equality of the full untagged distributions, independent of truncating n.
    if left.observe(t) != right.observe(t):
        raise ArithmeticError("Untagged distributions differ")
    records = []
    for machine in (left, right):
        c = observe(machine, t)
        decoded = decode(t, c)
        if c[1] != 1 or c != decoded.encode():
            raise ArithmeticError("Unexpected bounded program")
        records.append(dict(C2=c[2], C5=c[5], C10=c[10],
                            square=[[decoded(a, b) for b in range(2)] for a in range(2)]))
    if records[0]["C10"] == records[1]["C10"]:
        raise ArithmeticError("Missing separation")
    return records


def compare(programs, table):
    """Check representatives and exponents far outside the recovered grid."""
    grid = [*range(table.t+1), table.t+1, table.t+37]
    for a, b in product(grid, repeat=2):
        x = 35 * 2**a * 3**b
        for program, limit in programs:
            pc, x, _ = program.run(x, limit)
            if pc is not HALT:
                x = None
                break
        value = table(a, b)
        predicted = None if value is None else 35 * 2**value[0] * 3**value[1]
        if predicted != x:
            raise ArithmeticError((a, b, x, predicted))
    return len(grid)**2


def two_sites():
    targets = (HALT, 0, 1)
    sites = [Site(U, dest) for dest in targets]
    sites += [Site(r, yes, no) for r, yes, no in product((T, D), targets, targets)]
    summaries = []
    for t in (0, 1, 2, 3, 5):
        inputs = 0
        signatures = set()
        for pair in product(sites, repeat=2):
            machine = Machine(pair)
            c = observe(machine, t)
            table = decode(t, c)
            inputs += compare([(machine, t)], table)
            if table.encode() != c:
                raise ArithmeticError((t, pair))
            signatures.add(table)
        summaries.append(dict(t=t, machines=len(sites)**2, coefficients=len(c),
                              partial_maps=len(signatures), inputs=inputs))
    return summaries


def joined(first, second, t, s):
    """Oracle with separate deadlines and one tag attached before both stages."""
    weights = first.observe(t, tagged_input(t+s))
    middle = {(0, d): w for (pc, d), w in weights.items() if pc is HALT}
    final = second.observe(s, middle)
    return [(d, w) for (pc, d), w in final.items() if pc is HALT]


def composition():
    cases = [(MOVE, 4), (ADD, 5), (HALF, 7), (REVERSE_HALF, 6), (DOUBLE_BACK, 4),
             (PARTIAL, 3), (CYCLE, 2), (collision(True), 6), (collision(False), 6)]
    tables = [decode(t, observe(machine, t)) for machine, t in cases]
    inputs = coefficients = 0
    for i, j in product(range(len(cases)), repeat=2):
        first, t = cases[i]
        second, s = cases[j]
        result = tables[i].then(tables[j])
        inputs += compare([cases[i], cases[j]], result)
        predicted = result.encode()
        weights = joined(first, second, t, s)
        for m, estimate in predicted.items():
            actual = sum((w * gcd(m, d) for d, w in weights), Fraction())
            if actual != estimate:
                raise ArithmeticError((i, j, m, actual, estimate))
        coefficients += len(predicted)
    return dict(pairs=len(cases)**2, inputs=inputs, coefficients=coefficients)


def python_example():
    # Reverse half returns (a + b//2, 0), then move transfers the sum to B.
    t, s = 12, 9
    first = decode(t, observe(REVERSE_HALF, t))
    second = decode(s, observe(MOVE, s))
    result = first.then(second)
    prefix = []
    for a, b in product(range(16), repeat=2):
        middle = a + b//2
        valid = 3*(b//2) + b%2 + 1 <= t and middle + 1 <= s
        expected = (0, middle) if valid else None
        if result(a, b) != expected:
            raise ArithmeticError((a, b))
        if a == 4 and b < 10:
            prefix.append(result(a, b))
    return dict(deadlines=[t, s], inputs=256, fixed_a=4, b_0_to_9=prefix)


if __name__ == "__main__":
    report = dict(collision=check_collision(), two_sites=two_sites(),
                  composition=composition(), python=python_example())
    output = json.dumps(report, indent=2, default=str)
    Path(__file__).with_name("tagged_results.json").write_text(output + "\n", encoding="utf-8")
    print(output)
