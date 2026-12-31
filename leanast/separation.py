"""Exact separation ranks and dilation differences of the saved Lean expressions."""
import ast
import json
import math
import re
import tempfile
from collections import Counter
from pathlib import Path

from library import HERE, analyze, lean, model

BASES = (2, 3, 4, 5, 10)


def sample_indices(p, b):
    """Spanning rows and columns for the infinite matrix f(b**a * m), b ∤ m."""
    seen = {}
    a, power = 0, 1
    while power < p.start:
        a, power = a + 1, power * b
    while power % p.D not in seen:
        seen[power % p.D] = a
        a, power = a + 1, power * b
    first = seen[power % p.D]
    period = a - first
    rows = range(first + period * (p.d + 1))

    cols = [m for m in range(1, p.start) if m % b]
    for m in range(p.start, p.start + p.D):
        if m % b == 0 and p.D % b == 0:
            continue
        count = 0
        while count <= p.d:
            if m % b:
                cols.append(m)
                count += 1
            m += p.D
    return rows, sorted(cols)


def rank(p, b, *, stop_after=None):
    """Return rank and a witnessing minor, capped at stop_after if specified."""
    rows, cols = sample_indices(p, b)
    # Fraction-free row reduction. The pivot indices specify a nonzero minor.
    pivots = []
    for a in rows:
        scale = b**a
        v = [p.f(scale*m) for m in cols]
        for _, j, w in pivots:
            if v[j]:
                x, y = w[j], v[j]
                v = [x*z - y*t for z, t in zip(v, w)]
                g = math.gcd(*v)
                if g > 1:
                    v = [z//g for z in v]
        j = next((i for i, z in enumerate(v) if z), None)
        if j is not None:
            pivots.append((a, j, v))
            if len(pivots) == stop_after:
                break
    return dict(rank=len(pivots), shape=[len(rows), len(cols)],
                exponents=[a for a, _, _ in pivots],
                cofactors=[cols[j] for _, j, _ in pivots])


def check_minor(p, b, result):
    """Independently check the stored lower bound by exact rational elimination."""
    from fractions import Fraction

    cols = result["cofactors"]
    matrix = [[Fraction(p.f(b**a * m)) for m in cols] for a in result["exponents"]]
    assert len(matrix) == len(cols) == result["rank"]
    for j, row in enumerate(matrix):
        assert row[j], (b, j, result)
        for v in matrix[j+1:]:
            if v[j]:
                ratio = v[j] / row[j]
                for i in range(j, len(cols)):
                    v[i] -= ratio * row[i]


def differences(q):
    """Screen all 2 <= u < q for a normalized, completely multiplicative sign."""
    out = []
    for u in range(2, q):
        diffs = [u*n % q - n for n in range(q)]
        if not all(x in (0, u-1, 1-u) for x in diffs):
            continue
        h = [x//(u-1) for x in diffs]
        witness = next(([x, y] for x in range(1, q) for y in range(1, q)
                        if h[x*y % q] != h[x]*h[y]), None)
        out.append(dict(multiplier=u, counterexample=witness))
    return out


def main():
    saved = json.loads((HERE / "library.json").read_text())
    groups = {}
    for expr in saved["records"]:
        groups.setdefault(analyze(expr)["full"], []).append(expr)
    assert len(groups) == saved["classes"]
    cases = []
    for forms in groups.values():
        expr = min(forms, key=lambda x: (len(x), x))
        p = model(ast.parse(expr, mode="eval").body)
        bases = {b: rank(p, b) for b in BASES}
        for b, result in bases.items():
            check_minor(p, b, result)
        cases.append(dict(expr=expr, forms=forms, bases=bases))
    hist = {b: dict(sorted(Counter(c["bases"][b]["rank"] for c in cases).items()))
            for b in BASES}
    moduli = sorted(int(m[1]) for expr in saved["records"]
                    if (m := re.fullmatch(r"\(n%(\d+)\)", expr)) and int(m[1]) >= 2)
    actual = {q: differences(q) for q in moduli}
    passing = [(q, t["multiplier"]) for q in range(3, 257)
               for t in differences(q) if t["counterexample"] is None]
    assert passing == [(3, 2), (4, 3), (8, 5)]
    ranks = {s: c["bases"][2]["rank"] for c in cases for s in c["forms"]}
    assert ranks["(n+1)"] == 2 and ranks["(0*n)"] == 0
    for q in moduli:
        if q & (q-1) == 0:
            assert ranks[f"(n%{q})"] == q.bit_length()-1
    with tempfile.TemporaryDirectory() as tmp:
        lean("leanast/Characters.lean", tmp, True)
        print(lean("leanast/Separation.lean", tmp).strip())
        print(lean("leanast/Differences.lean", tmp).strip())
    out = dict(histograms=hist, actual_moduli=actual, passing_through_256=passing, cases=cases)
    (HERE / "separation.json").write_text(json.dumps(out, indent=1)+"\n")
    print(hist)
    print(actual)


if __name__ == "__main__":
    main()
