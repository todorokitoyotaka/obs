"""Lean Expr census, Unit2 execution, and independent Dirichlet coefficient checks."""
import ast
import json
import math
import os
import re
import subprocess
import sys
import tempfile
from collections import defaultdict
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))
from aststudy.experiment import lower, signature
from lfun import from_source, from_values, is_character, reduce_character
from compiler import compile_nat, run


def lean_files():
    with tempfile.TemporaryDirectory() as tmp:
        def lean(*args):
            result = subprocess.run(["lean", *args], cwd=ROOT, env=dict(os.environ, LEAN_PATH=tmp),
                                    capture_output=True, text=True)
            if result.returncode or "sorry" in result.stdout + result.stderr or "error:" in result.stdout:
                raise RuntimeError(result.stderr + result.stdout[-3000:])
            return result.stdout

        for stem in ["unit/Unit", "aststudy/Patterns"]:
            target = Path(tmp, stem + ".olean")
            target.parent.mkdir()
            lean("-o", target, stem + ".lean")
        return lean("leanast/Extract.lean"), lean("leanast/Characters.lean")


def scalar(text):
    body = ast.parse(text, mode="eval").body
    return ast.unparse(body), from_source(lower(body))


def init_observation(key, values):
    """A_m = m times the density of m | output. Verify on full input periods
    using only points already evaluated inside Lean. See LEAN_AST.md for formulas.
    """
    if len(key) == 1:
        coeff = dict(key[0])
        if not coeff:
            kind = "zero"
        elif coeff == {2: 1}:
            kind = "square"
        elif coeff == {1: 2}:
            kind = "double"
        elif coeff.get(1) == 1 and set(coeff) <= {0, 1}:
            kind = "translate"
        else:
            raise ValueError(key)
    elif key == signature(from_source(f"n%{len(key)}")):
        kind = "remainder"
    elif key == signature(from_source(f"n//{len(key)}")):
        kind = "quotient"
    else:
        raise ValueError(key)
    observed = []
    for m in range(1, 65):
        size = {"remainder": len(key), "quotient": len(key)*m}.get(kind, m)
        if size > len(values):
            break
        obs = Fraction(m * sum(y % m == 0 for y in values[:size]), size)
        expected = {"zero": m, "translate": 1, "double": math.gcd(m, 2), "quotient": 1,
                    "square": max(x for x in range(1, m+1) if m % (x*x) == 0),
                    "remainder": Fraction(m * ((len(key)+m-1)//m), len(key))}[kind]
        assert obs == expected
        observed.append(str(obs))
    return dict(kind=kind, checked_to=len(observed), coefficients=observed[:6])


def census(raw):
    prev = json.loads((ROOT / "aststudy/results.json").read_text())
    python = {signature(scalar(g["expressions"][0])[1]): g["expressions"] for g in prev["groups"]}
    sites, values, totals = defaultdict(lambda: defaultdict(list)), {}, {}
    for line in raw.splitlines():
        if line.startswith("TOTAL "):
            totals = dict(json.loads(line[6:]))
        if line.startswith("AST "):
            section, (theorem, items) = json.loads(line[4:])
            for text in items:
                sites[section][text].append(theorem)
        if line.startswith("VALUES "):
            text, vals = json.loads(line[7:])
            values[text] = vals

    assert set(totals) == set(sites) == {"init", "unit", "ported"}
    assert set(values) == {k for group in sites.values() for k in group}
    out, compiled, by_section = {}, {}, {}
    shared = {s for g in prev["groups"] if len(g["expressions"]) > 1 for s in g["expressions"]}
    for section, counts in sorted(sites.items()):
        groups, skipped, readings = defaultdict(list), {}, {}
        for text, locs in sorted(counts.items()):
            try:
                name, series = scalar(text)
            except ValueError:
                skipped[text] = len(locs)
                continue
            # The AST controls the finite bound. Recover the coefficients again
            # from Lean reductions, and compare with the translated expression.
            vals = values[text]
            assert len(vals) == 65 and series.tests < len(vals), text
            d = series.tests // series.D - 1
            recovered = from_values(lambda ns: [vals[i] for i in ns], series.D, d)
            key = signature(recovered)
            assert key == signature(series) and all(series.term(i) == x for i, x in enumerate(vals[1:], 1))
            row = dict(expression=name, occurrences=len(locs), examples=sorted(set(locs))[:3])
            groups[key].append(row)
            if section == "init":
                readings[key] = init_observation(key, vals)
            if (section == "ported" and name in shared) or (section == "init" and name == "n + n"):
                compiled[name] = vals
        matches = [dict(lean=rows, python=python.get(key, []), period=len(key))
                   for key, rows in groups.items()]
        for key, group in zip(groups, matches):
            group["value_polynomials"] = [{k: str(c) for k, c in row} for row in key]
            if key in readings:
                group["old_obs"] = readings[key]
        by_section[section] = dict(theorems=totals[section], occurrences=sum(map(len, counts.values())),
                                   forms=len(counts), covered=len(counts)-len(skipped), classes=len(groups),
                                   python_matches=sum(bool(g["python"]) for g in matches))
        out[section] = dict(classes=matches, skipped=skipped)
    assert shared <= compiled.keys() and "n + n" in compiled
    # Real reduction tests. Keep the shared-graph order fixed.
    samples = {}
    for name, vals in sorted(compiled.items()):
        program = compile_nat(name)
        observed = [run(program, i)[0] for i in range(8)]
        assert observed == vals[:8], (name, observed, vals[:8])
        samples[name] = observed
    return dict(summary=by_section, sections=out, unit2_samples=samples)


def liouville(n):
    # lambda(p^j) = (-1)^j, coefficients of zeta(2s)/zeta(s).
    a = [0, 1] + [0]*(n-1)
    for i in range(2, n+1):
        p = next(k for k in range(2, i+1) if i % k == 0)
        a[i] = -a[i//p]
    return a


def recover(values):
    n = len(values)-1
    roots = [0] + [sum(y % m == 0 for y in values[:m]) for m in range(1, n+1)]
    lam, chi = liouville(n), [0]*(n+1)
    for k in range(1, n+1):
        for j in range(1, n//k+1):
            chi[k*j] += roots[k]*lam[j]
    return roots, chi


def characters(raw):
    hits, quadratics, controls = {}, {}, {}
    for line in raw.splitlines():
        if line.startswith(("HIT ", "QUAD ")):
            tag, k, vs = line.split(" ", 2)
            (hits if tag == "HIT" else quadratics)[int(k)] = json.loads(vs)
        if line.startswith(("NAT ", "INT ")):
            tag, vs = line.split(" ", 1)
            controls[tag] = json.loads(vs)
    assert len(hits) == 4 and set(quadratics) == {1, -2, 2}
    assert controls["INT"] == hits[170]
    assert controls["NAT"][9] != controls["NAT"][3]**2
    assert all(2*y == i%2 + controls["INT"][i] for i, y in enumerate(controls["NAT"]))
    # Identify *after* enumeration by the two supplementary laws for odd n.
    def signs(n):
        if not n % 2:
            return [0]*4
        a, b = (-1)**((n-1)//2), (-1)**((n*n-1)//8)
        return [1, a, b, a*b]

    labels = ["principal_mod_2", "chi_-4", "chi_8", "chi_-8"]
    reference = {"chi_-4": math.pi/4, "chi_8": math.asinh(1)/math.sqrt(2),
                 "chi_-8": math.pi/math.sqrt(8)}
    found, records = {}, []
    for mask, row in sorted(hits.items()):
        assert len(row) == 16
        assert all(y == 0 if i%2 == 0 else abs(y) == 1 for i, y in enumerate(row))
        j, = [j for j in range(4) if all(v == signs(n)[j] for n, v in enumerate(row))]
        label = labels[j]
        found[label] = row
        L = from_values(lambda ns: [row[n%16] for n in ns], 16, 0)
        table = L.periodic()
        assert is_character(table)
        period = len(table)
        red = reduce_character(row[:period])
        assert red["values"] == row[:period] and red["repeats"] and red["period_proved"]
        item = dict(mask=mask, name=label, period=period, values_from_zero=row[:period],
                    at_zero=str(L.at(0)), unit2_steps=red["period_steps"])
        if label in reference:
            assert abs(L(1)-reference[label]) < 1e-10
            item["at_one"] = round(L(1).real, 12)
        else:
            assert L.residue(0) == 1/2
            item["residue"] = "1/2"
        records.append(item)

    checks = {}
    for c, seq in sorted(quadratics.items()):
        assert len(seq) == 1200 and all(y == x*x+c for x, y in enumerate(seq))
        roots, recovered = recover(seq)
        name, = [name for name, row in found.items() if
                 all(recovered[n] == row[n%16] for n in range(1, len(seq)))]
        checks[c] = dict(matches=name, checked=len(seq)-1, roots=roots[1:17],
                         recovered=recovered[1:17], raw_mismatches=sum(
                             a != b for a, b in zip(roots, recovered)))
    assert {c: r["matches"] for c, r in checks.items()} == {1: "chi_-4", -2: "chi_8", 2: "chi_-8"}
    return dict(hits=records, controls=controls, quadratics=checks)


def main():
    sys.setrecursionlimit(8000)
    expr, mask = lean_files()
    analysis = census(expr)
    version_text = subprocess.check_output(["lean", "--version"], text=True)
    version = re.search(r"version ([^, )]+)", version_text).group(1)
    out = dict(lean=version, census=analysis, signs=characters(mask))
    print(analysis["summary"], "Unit2 programs", len(analysis["unit2_samples"]))
    for c, r in out["signs"]["quadratics"].items():
        print(f"x^2{c:+d} -> {r['matches']}, {r['checked']} coefficients")
    (HERE / "results.json").write_text(json.dumps(out, ensure_ascii=False, indent=1) + "\n")


if __name__ == "__main__":
    main()
