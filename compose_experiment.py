"""Finite observations of arithmetic SKI. Run with python3 -B compose_experiment.py."""

import csv
import json
from collections import Counter
from itertools import product
from math import fsum
from pathlib import Path

from arithmetic import compile_poly, search
from local_obs import Local, coefficients, divisors

HERE = Path(__file__).resolve().parent


def identity(x):
    return x


def successor(x):
    return x + 1


def double(x):
    return 2 * x


def square(x):
    return x * x


def gaussian(x):
    return x * x + 1


def idempotent(x):
    return x * x - x


def division_constraint(x, y, b):
    return (x - 2*y - b) * (x - 2*y - b) + (b*b - b) * (b*b - b)


def update(x):
    return 4*x*x + x + 1


def repeated_update():
    n, steps, seed = 65536, 1_000_000, 42
    raw = Local.sample(n, compile_poly(update).bind(n))
    step = Local.unpack(n, raw.pack())
    jump = step.iterate(steps)
    restored = Local.unpack(n, jump.pack())
    # Direct iteration on the seed, and an independent table for all initial states.
    x = seed
    for _ in range(steps):
        x = update(x) % n
    table = list(range(n))
    for bit in bin(steps)[2:]:
        table = [table[i] for i in table]
        if bit == "1":
            table = [update(i) % n for i in table]
    return {"modulus": n, "steps": steps, "seed": seed, "direct": x,
            "packed_result": restored(seed), "packed_hex": hex(jump.pack()),
            "different_outputs": len(set(table)),
            "table_mismatches": sum(restored(i) != y for i, y in enumerate(table))}


FUNCTIONS = (identity, successor, double, square, gaussian, idempotent)


def all_maps(n):
    # Every choice of the independent difference digits occurs.
    ranges = [range(n // g) for g in divisors(n)]
    for digits in product(*ranges):
        yield Local(n, digits)


def profiles(n):
    maps = list(all_maps(n))
    tables = [tuple(f(x) for x in range(n)) for f in maps]
    masks = [tuple(y == 0 for y in row) for row in tables]
    histograms = [tuple(row.count(y) for y in range(n)) for row in tables]
    result = {
        "n": n, "counts": len(set(map(sum, masks))), "masks": len(set(masks)),
        "histograms": len(set(histograms)), "tables": len(set(tables)),
        "digits": len(maps), "samples": len(divisors(n)), "bits": maps[0].bits(),
    }
    if n <= 6:
        scalar_outcomes = {}
        wrong_table = wrong_count = 0
        for i, outer in enumerate(maps):
            for j, inner in enumerate(maps):
                row = tuple(tables[i][y] for y in tables[j])
                key = (sum(masks[i]), sum(masks[j]))
                scalar_outcomes.setdefault(key, set()).add(row.count(0))
                composed = outer.compose(inner)
                wrong_table += tuple(composed(x) for x in range(n)) != row
                dot = sum(a*b for a, b in zip(masks[i], histograms[j]))
                wrong_count += dot != row.count(0)
        result.update(pairs=len(maps)**2, table_mismatches=wrong_table,
                      dot_mismatches=wrong_count, count_pairs=len(scalar_outcomes),
                      ambiguous_pairs=sum(len(v) > 1 for v in scalar_outcomes.values()))
    return result


def pipeline():
    programs = {f: compile_poly(f) for f in FUNCTIONS}
    stats = Counter()
    for n in range(2, 65):
        local = {f: Local.sample(n, p.bind(n)) for f, p in programs.items()}
        for f, g in product(FUNCTIONS, repeat=2):
            h = local[f].compose(local[g])
            for x in range(n):
                stats["observations"] += 1
                stats["differences"] += h(x) != f(g(x)) % n
    series = {f.__name__: coefficients(p, 128) for f, p in programs.items()}
    with (HERE / "arithmetic_coefficients.csv").open("w", newline="", encoding="utf-8") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(["n", *series])
        for n, row in enumerate(zip(*series.values()), 1):
            writer.writerow([n, *row])
            for f, a in zip(FUNCTIONS, row):
                stats["coefficients"] += 1
                stats["crt_differences"] += a != sum(f(x) % n == 0 for x in range(n))
    stats["obs_128_s2"] = {name: fsum(a/n**2 for n, a in enumerate(values, 1))
                           for name, values in series.items()}
    return dict(stats)


def main():
    constraint = compile_poly(division_constraint)
    report = {
        "profiles": [profiles(n) for n in (2, 3, 4, 6, 8, 12)],
        "pipeline": pipeline(),
        "repeated_update": repeated_update(),
        "storage": [{"n": n, "samples": len(divisors(n)),
                     "bits": Local.sample(n, square).bits()} for n in (16, 64, 256, 65536)],
        "division_by_two": {x: search(constraint, (x,), budget=100) for x in (0, 1, 8, 9, 17, 100)},
    }
    text = json.dumps(report, indent=2)
    (HERE / "composition.json").write_text(text + "\n", encoding="utf-8")
    print(text)


if __name__ == "__main__":
    main()
