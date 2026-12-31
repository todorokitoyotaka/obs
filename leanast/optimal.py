"""Choose bases for exact separation of the Lean and Python expression sets.

Run from the repository root with python3 -B leanast/optimal.py.
The finite bound, joint objective and small-base exclusions are in OPTIMAL.md.
"""
import argparse
import ast
import json
import math
import tempfile
from collections import Counter
from dataclasses import dataclass, field
from fractions import Fraction
from functools import lru_cache

from library import HERE, ROOT, Model, Outside, analyze, lean, model
from separation import check_minor, rank, sample_indices
from aststudy.experiment import from_source, lower, signature


@dataclass
class Case:
    p: Model
    tail: tuple
    corrections: tuple
    names: dict = field(default_factory=dict)

    @classmethod
    def create(cls, key, f):
        tail, corrections = key
        degree = max((k for row in tail for k, _ in row), default=0)
        start = max((n+1 for n, _ in corrections), default=1)
        return cls(Model(f, len(tail), degree, start), tail, corrections)

    def bound(self):
        # Non-divisors of D see all polynomial coefficients at residue 0.
        powers = {k for row in self.tail for k, _ in row}
        h = len(self.tail[-1])
        extra = bool(self.corrections) or len(powers) > h
        D = self.p.D
        if extra:
            limit = ((max(self.p.start, 2) + D - 1) // D) * D
        else:
            limit = D + 1
        return limit, h + int(extra)


def corpus():
    groups = {}

    def add(lang, names, key, f):
        case = groups.setdefault(key, Case.create(key, f))
        assert lang not in case.names
        case.names[lang] = names
        p = case.p
        if p.f is not f:
            assert all(f(n) == p.f(n) for n in range(1, p.start + p.D*(p.d+1)))

    lean_data = json.loads((HERE / "separation.json").read_text())
    for row in lean_data["cases"]:
        text = row["expr"]
        f = model(ast.parse(text, mode="eval").body).f
        add("lean", row["forms"], analyze(text)["full"], f)
    python_data = json.loads((ROOT / "aststudy/results.json").read_text())
    for group in python_data["groups"]:
        names = group["expressions"]
        series = from_source(lower(ast.parse(names[0], mode="eval").body))
        tail = signature(series)
        assert len(tail) == group["period"]

        def value(n, rows=tail):
            x = sum((c * n**k for k, c in rows[(n-1) % len(rows)]), 0)
            assert x.denominator == 1
            return int(x)
        add("python", names, (tail, ()), value)
    return list(groups.values())


def factors(p, b, best):
    """Find C such that M = M[:,J] C M[I,:], then check the spanning grid."""
    I, J = best["exponents"], best["cofactors"]
    size = len(I)
    matrix = [[Fraction(p.f(b**a*m)) for m in J] +
              [Fraction(i == j) for j in range(size)] for i, a in enumerate(I)]
    # The pivot order was recorded during elimination, so no swaps are needed.
    for j, row in enumerate(matrix):
        matrix[j] = [v / row[j] for v in row]
        for k, other in enumerate(matrix):
            if k != j and other[j]:
                matrix[k] = [x - other[j]*y for x, y in zip(other, matrix[j])]
    inv = [row[size:] for row in matrix]
    rows, cols = sample_indices(p, b)
    for a in rows:
        weights = [sum(p.f(b**a*m)*inv[j][i] for j, m in enumerate(J))
                   for i in range(size)]
        for m in cols:
            assert sum(w*p.f(b**i*m) for w, i in zip(weights, I)) == p.f(b**a*m)
    return [[str(v) for v in row] for row in inv]


def optimum(case):
    p = case.p
    limit, lower_bound = case.bound()
    # All b > limit are non-divisors of D. At least one base in the
    # interval attains the non-divisor lower bound or improves on it.
    best = rank(p, limit)
    assert best["rank"] <= lower_bound
    base = limit
    for b in range(2, limit):
        if p.D % b and best["rank"] < lower_bound:
            continue
        attempt = rank(p, b, stop_after=best["rank"]+1)
        if p.D % b:
            assert attempt["rank"] >= min(lower_bound, best["rank"]+1)
        if (attempt["rank"], b) < (best["rank"], base):
            best, base = attempt, b
    check_minor(p, base, best)
    return dict(names=case.names, period=p.D, start=p.start, degree=p.d,
                limit=limit, nondivisor_lower_bound=lower_bound,
                smallest_base=base, minimum=best["rank"],
                exponents=best["exponents"], cofactors=best["cofactors"],
                inverse=factors(p, base, best))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--expr", help="one Nat expression in n (truncated subtraction, //, %%)")
    args = parser.parse_args()
    if args.expr is not None:
        try:
            f = model(ast.parse(args.expr, mode="eval").body).f
            case = Case.create(analyze(args.expr)["full"], f)
        except (Outside, SyntaxError) as exc:
            parser.error(str(exc))
        case.names["Nat"] = [args.expr]
        print(json.dumps(optimum(case), indent=2))
        return
    cases = corpus()
    rows = [optimum(c) for c in cases]
    ids = {lang: [i for i, c in enumerate(cases) if lang in c.names]
           for lang in ["lean", "python"]}
    ids["union"] = list(range(len(cases)))
    assert len(ids["lean"]) == 49 and len(ids["python"]) == 90

    @lru_cache(None)
    def at(i, b):
        p = cases[i].p
        result = rank(p, b)
        check_minor(p, b, result)
        assert result["rank"] >= rows[i]["minimum"]
        return result["rank"]

    for i, c in enumerate(cases):
        if "lean" in c.names:
            assert at(i, 6400) == rows[i]["minimum"]
    # Two Python expressions cannot both have rank 1. Thus a total gap
    # of one forces both Lean remainders to attain their own minima.
    def index(lang, name):
        return next(i for i in ids[lang] if name in cases[i].names[lang])

    conflicts = [index("python", s) for s in ("n % 2 * (n + 1)", "(n + 2) % 4")]
    mandatory = [index("lean", s) for s in ("(n%256)", "(n%100)")]
    assert len(set(conflicts + mandatory)) == 4
    assert all(rows[i]["minimum"] == 1 for i in conflicts + mandatory)
    L = math.lcm(*(c.p.D for c in cases))
    candidates = [b for b in range(2, L+2) if b%256 <= 1 and b%100 <= 1]
    assert candidates[0] == 6400
    gaps = {}
    for b in candidates:
        misses = {i: at(i, b)-row["minimum"] for i, row in enumerate(rows)
                  if at(i, b) > row["minimum"]}
        gaps[b] = dict(excess=sum(misses.values()), indices=misses)
    winner = next(b for b in candidates if gaps[b]["excess"] == 1)
    assert winner == 19201 and set(gaps[winner]["indices"]) == {conflicts[0]}
    assert all(min(at(i, 2), at(i, winner)) == row["minimum"] for i, row in enumerate(rows))

    summary = {}
    for lang, indices in ids.items():
        minima = [rows[i]["minimum"] for i in indices]
        totals = {b: sum(at(i, b) for i in indices) for b in (2, 6400, winner)}
        summary[lang] = dict(functions=len(indices), minima=dict(sorted(Counter(minima).items())),
                             sum_min=sum(minima), totals=totals,
                             improved_over_two=sum(at(i, 2) > rows[i]["minimum"] for i in indices))
    for i, row in enumerate(rows):
        row["ranks"] = {b: at(i, b) for b in (2, 6400, winner)}
    with tempfile.TemporaryDirectory() as tmp:
        print(lean("leanast/OptimalBase.lean", tmp).strip())
    out = dict(summary=summary, joint_base=winner, candidates=gaps, cases=rows)
    (HERE / "optimal.json").write_text(json.dumps(out, indent=1)+"\n")
    print(summary)
    print(gaps)
    for i, row in enumerate(rows):
        if row["smallest_base"] > 2:
            print(i, row["names"], row["smallest_base"], row["minimum"])


if __name__ == "__main__":
    main()
