"""Run division, periodicity, composition and Euler factor experiments."""

import csv
import json
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, prod
from pathlib import Path

from local_obs import prime_powers
from residue import chain, compile_residue

HERE = Path(__file__).resolve().parent


def half(x):
    return x // 2


def double(x):
    return 2 * x


def triangular(x):
    return x * (x + 1) // 2


def rounded_square(x):
    return (x*x + 1) // 2


def truncated_square(x):
    return x*x // 2


def nested(x):
    return ((x - 7) // 3 + (x + 2) % 4) // 2


def update(x):
    return (11*x + 5) // 10


def collatz(x):
    return x // 2 + (x % 2) * (x + 1)


FUNCTIONS = (half, double, triangular, rounded_square, truncated_square, nested, update, collatz)


def direct_period(values):
    """Independent reference using a full period of the Python function."""
    for i in range(1, len(values) + 1):
        if len(values) % i == 0 and values == values[i:] + values[:i]:
            return i


def composition(programs):
    totals = Counter()
    examples = {}
    for n in range(1, 17):
        for outer, inner in product(FUNCTIONS, repeat=2):
            f, g = programs[outer], programs[inner]
            h = chain(n, g, f)
            size = n * f.width * g.width
            row = [outer(inner(x)) % n for x in range(size)]
            totals["maps"] += 1
            totals["period_mismatches"] += h.period != direct_period(row)
            totals["values"] += 2 * size
            totals["value_mismatches"] += sum(
                h(x) != outer(inner(x)) % n for x in range(-size, size))
            totals["coefficient_mismatches"] += h.coefficient() != Fraction(n*row.count(0), size)
            if n == 8 and (outer, inner) in ((half, double), (double, half), (half, half)):
                examples[f"{outer.__name__}({inner.__name__}(x))"] = {
                    "output_modulus": n, "intermediate_modulus": f.observe(n).period,
                    "input_modulus": h.period, "bound": size,
                }
    return {"counts": dict(totals), "examples": examples}


def branch_model(fn, q):
    """Counts on each of the two input branches, for prime powers q > 1."""
    if fn is triangular:
        return (1, 1) if q % 2 == 0 else (2, 2)
    if fn in (rounded_square, truncated_square):
        if q % 2 == 0:
            return 2 ** (q.bit_length() // 2), 0 if fn is rounded_square else min(q, 4)
        p = next(i for i in range(3, q + 1, 2) if q % i == 0)
        root_count = 1
        while q % (p*p) == 0:
            root_count *= p
            q //= p*p
        return root_count, 2 if fn is truncated_square or p % 4 == 1 else 0
    if fn is collatz:
        return 1, int(q % 3 != 0)
    raise ValueError(fn)


def model(fn, n):
    factors = [branch_model(fn, q) for q in prime_powers(n)]
    return Fraction(sum(prod(pair[i] for pair in factors) for i in range(2)), 2)


def series(programs, limit):
    rows = {fn: list(p.coefficients(limit)) for fn, p in programs.items()}
    summary = {}
    for fn, values in rows.items():
        width = programs[fn].width
        direct = [Fraction(sum(fn(x) % n == 0 for x in range(n*width)), width)
                  for n in range(1, limit + 1)]
        failures = []
        for a in range(2, limit + 1):
            for b in range(a + 1, limit // a + 1):
                if gcd(a, b) != 1:
                    continue
                expected = values[a-1] * values[b-1]
                if values[a*b-1] != expected:
                    failures.append((a, b, str(values[a*b-1]), str(expected)))
        info = {"width": width, "coefficients": limit,
                "direct_mismatches": sum(a != b for a, b in zip(values, direct)),
                "nonmultiplicative_pairs": len(failures),
                "first_counterexample": failures[0] if failures else None}
        if fn in (triangular, rounded_square, truncated_square, collatz):
            info["formula_mismatches"] = sum(
                values[n-1] != model(fn, n)
                for n in range(1, limit + 1))
        summary[fn.__name__] = info
    with (HERE / "residue_coefficients.csv").open("w", newline="", encoding="utf-8") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(["n", *(fn.__name__ for fn in rows)])
        for n, row in enumerate(zip(*rows.values()), 1):
            writer.writerow([n, *row])
    return summary


def iterations(program):
    results = []
    for k in range(1, 9):
        stats = Counter()
        for n in range(2, 33):
            h = chain(n, *([program] * k))
            row = list(range(n * 2**k))
            for _ in range(k):
                row = [x//2 if x % 2 == 0 else (3*x+1)//2 for x in row]
            residues = [y % n for y in row]
            stats["values"] += len(row)
            stats["value_mismatches"] += sum(h(x) != y for x, y in enumerate(residues))
            stats["period_mismatches"] += h.period != direct_period(residues)
            model = Fraction(1, 2**k) if n % 3 == 0 else 1
            stats["formula_mismatches"] += h.coefficient() != model
        results.append({"k": k, **stats})
    return results


def main():
    programs = {fn: compile_residue(fn) for fn in FUNCTIONS}
    report = {"composition": composition(programs), "series": series(programs, 128),
              "collatz": iterations(programs[collatz])}
    data = json.dumps(report, indent=2)
    (HERE / "residue_results.json").write_text(data + "\n", encoding="utf-8")
    print(data)


if __name__ == "__main__":
    main()
