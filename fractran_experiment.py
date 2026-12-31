"""Compare the exact series, direct FRACTRAN execution and arithmetic SKI."""

import json
from fractions import Fraction
from math import lcm
from pathlib import Path

from fractran import Fractran, coefficient, evolve, from_correction, to_correction
from residue import chain, compile_residue
from residue_experiment import rounded_square, truncated_square, collatz


def transfer(x):
    return x + (1 - x % 2) * (x // 2)


def transfer_formula(steps):
    terms = {}
    for i in range(steps + 1):
        d = 3**i
        phi = d - d//3
        terms[d] = Fraction(phi, 2**i)
        if i < steps:
            terms[2*d] = Fraction(phi, 2**steps) - terms[d]
    return terms


def direct_comparison(ratios, max_steps):
    program = Fractran(ratios)
    denominator = lcm(*(r.denominator for r in program.rules))
    counts = mismatches = states = 0
    for steps in range(max_steps + 1):
        width = denominator**steps
        terms = program.correction(program.distribution(steps))
        for n in range(1, 25):
            # An independent enumeration uses the sufficient period n*D^steps.
            roots = sum(program.run(x, steps) % n == 0 for x in range(1, n*width + 1))
            mismatches += Fraction(roots, width) != coefficient(terms, n)
            counts += 1
            states += n*width
    return {"rules": ratios, "max_steps": max_steps, "coefficients": counts,
            "positive_inputs": states, "mismatches": mismatches}


def compose_corrections(cases):
    """Compare operator composition to interval splitting and direct execution."""
    counts = mismatches = box_differences = 0
    for inner_rules, _ in cases:
        inner = Fractran(inner_rules)
        initial = inner.correction(inner.distribution(1))
        for outer_rules, _ in cases:
            outer = Fractran(outer_rules)
            terms = evolve(initial, outer)
            # One common set of primes for the independent band calculation.
            combined = Fractran([*inner_rules, *outer_rules])
            before = Fractran(inner_rules, ambient_primes=combined.primes)
            after = Fractran(outer_rules, ambient_primes=combined.primes)
            boxes = after.advance(before.distribution(1))
            box_differences += terms != combined.correction(boxes)
            width = lcm(*(r.denominator for r in inner.rules)) * lcm(*(r.denominator for r in outer.rules))
            for n in range(1, 25):
                roots = sum(outer.run(inner.run(x, 1), 1) % n == 0 for x in range(1, n*width+1))
                counts += 1
                mismatches += coefficient(terms, n) != Fraction(roots, width)
    return {"pairs": len(cases)**2, "interval_mismatches": box_differences,
            "coefficients": counts, "direct_mismatches": mismatches}


def mixed_pipeline(cases):
    """Use SKI coefficients of nonlinear functions as inputs to FRACTRAN."""
    rows = {}
    for fn in (rounded_square, truncated_square, collatz):
        inner = compile_residue(fn)
        counts = mismatches = 0
        for rules, _ in cases:
            outer = Fractran(rules)
            denominator = lcm(*(r.denominator for r in outer.rules))
            values = list(inner.coefficients(24 * denominator))
            width = inner.width * denominator
            for n in range(1, 25):
                predicted = sum(w * values[q-1] for q, w in outer.pull(n).items())
                roots = sum(outer.run(fn(x), 1) % n == 0 for x in range(2, n*width+2))
                counts += 1
                mismatches += predicted != Fraction(roots, width)
        rows[fn.__name__] = {"coefficients": counts, "mismatches": mismatches}
    return rows


def main():
    addition = Fractran([(3, 2)])
    ski = compile_residue(transfer)
    cases = [
        ([(3, 2)], 6),
        ([(3, 2), (5, 3)], 4),
        ([(5, 3), (3, 2)], 4),
        ([(5, 6), (3, 2), (2, 3)], 3),
        ([(2, 1)], 5),
    ]
    report = {"direct": [direct_comparison(*case) for case in cases]}
    report["composition"] = compose_corrections(cases)
    report["mixed"] = mixed_pipeline(cases)
    mismatches = 0
    for k in range(7):
        terms = addition.correction(addition.distribution(k))
        for n in range(1, 25):
            obs = chain(n, *([ski] * k))
            mismatches += obs.coefficient() != coefficient(terms, n)
    report["ski"] = {"coefficients": 7 * 24, "mismatches": mismatches}
    report["transfer"] = {}
    for k in (0, 1, 2, 4, 8, 16, 32, 64, 128):
        boxes = addition.distribution(k)
        terms = addition.correction(boxes)
        summary = {"boxes": len(boxes), "terms": len(terms),
                   "formula_equal": terms == transfer_formula(k),
                   "operator_equal": terms == evolve({1: 1}, addition, k),
                   "inversion_equal": terms == to_correction(from_correction(terms))}
        if k <= 4:
            summary["correction"] = {d: str(c) for d, c in terms.items()}
        report["transfer"][k] = summary
    report["addition"] = {"a": 17, "b": 25, "state_after_17": addition.run(2**17 * 3**25, 17),
                          "expected": 3**42}
    data = json.dumps(report, indent=2)
    Path(__file__).with_name("fractran_results.json").write_text(data + "\n", encoding="utf-8")
    print(data)


if __name__ == "__main__":
    main()
