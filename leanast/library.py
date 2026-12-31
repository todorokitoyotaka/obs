"""Cross-library search over Lean.Expr fragments. Run from the repository root."""
import ast
import json
import math
import operator
import os
import subprocess
import sys
import tempfile
from collections import Counter, defaultdict
from dataclasses import dataclass, replace
from itertools import combinations
from pathlib import Path
from typing import Callable

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))
from aststudy.experiment import signature
from lfun import from_values


@dataclass
class Model:
    # On n = D*q+r from start on, f is an integer polynomial in q.
    f: Callable[[int], int]
    D: int = 1
    d: int = 0
    start: int = 1


class Outside(ValueError):
    pass


def model(t):
    if isinstance(t, ast.Name) and t.id == "n":
        return Model(lambda n: n, d=1)
    if isinstance(t, ast.Constant) and type(t.value) is int and t.value >= 0:
        return Model(lambda n: t.value)
    if not isinstance(t, ast.BinOp):
        raise Outside("syntax")
    a, b = model(t.left), model(t.right)
    D, d, start = math.lcm(a.D, b.D), max(a.d, b.d), max(a.start, b.start)
    if isinstance(t.op, ast.Sub):
        # Nat subtraction truncates at zero. Restrict each operand to an
        # affine tail. After |gap| more steps an integral slope cannot cross.
        if D != 1 or d > 1:
            raise Outside("nonlinear subtraction")
        gap = a.f(start) - b.f(start)
        slope = a.f(start+1) - b.f(start+1) - gap
        if gap*slope < 0:
            start += abs(gap)
        return Model(lambda n: max(0, a.f(n)-b.f(n)), D, d, start)
    if isinstance(t.op, (ast.Add, ast.Mult)):
        mul = isinstance(t.op, ast.Mult)
        op = operator.mul if mul else operator.add
        return Model(lambda n: op(a.f(n), b.f(n)), D, a.d+b.d if mul else d, start)
    if isinstance(t.op, ast.BitAnd) and isinstance(t.left, ast.Constant):
        a, b = b, a
    if b.d != 0 or b.D != 1 or b.start != 1:
        raise Outside("variable exponent, mask, shift or divisor")
    m = b.f(1)
    if isinstance(t.op, ast.Pow) and m <= 4:
        return Model(lambda n: a.f(n)**m, a.D, m*a.d, a.start)
    if isinstance(t.op, ast.LShift) and m <= 8:
        return Model(lambda n: a.f(n) << m, a.D, a.d, a.start)
    if isinstance(t.op, ast.RShift) and m <= 8:
        m = 2**m
    elif isinstance(t.op, ast.BitAnd) and m & (m+1) == 0:
        m += 1
    elif not isinstance(t.op, (ast.FloorDiv, ast.Mod)):
        raise Outside("unsupported exponent, mask or shift")
    rem = isinstance(t.op, (ast.BitAnd, ast.Mod))
    if not m:  # In Lean, n % 0 = n and n / 0 = 0.
        return a if rem else Model(lambda _: 0)
    # q = m*u + j. All positive-degree coefficients in u are divisible by m.
    op = operator.mod if rem else operator.floordiv
    return Model(lambda n: op(a.f(n), m), a.D*m, 0 if rem else a.d, a.start)


def analyze(text):
    p = model(ast.parse(text, mode="eval").body)
    if p.start > 256 or p.D > 256 or p.d > 4:
        raise Outside("period, degree or prefix cap")
    series = from_values(lambda ns: [p.f(n) for n in ns], p.D, p.d, p.start)
    tail = signature(replace(series, finite={}))
    corrections = tuple(sorted((n, c) for n, c in series.finite.items() if c))
    poles = tuple((k+1, series.residue(k)) for k in range(p.d+1) if series.residue(k))
    zeros = (series.at(0), series.at(1))
    # Four exact keys, each finer than the previous one. The final comparison
    # uses all coefficients, including any exceptional positive arguments.
    return dict(origin=p.f(0), sample=tuple(p.f(i) for i in (1, 2, 3)),
                poles=poles, special=zeros, full=(tail, corrections))


def lean(file, directory, compile_module=False):
    args = ["lean"]
    if compile_module:
        out = Path(directory, file).with_suffix(".olean")
        out.parent.mkdir(parents=True, exist_ok=True)
        args.extend(["-o", str(out)])
    p = subprocess.run([*args, str(file)], cwd=ROOT, env=dict(os.environ, LEAN_PATH=directory),
                       text=True, capture_output=True)
    if p.returncode or "sorry" in p.stdout + p.stderr or "error:" in p.stdout:
        raise RuntimeError(p.stderr + p.stdout[-4000:])
    return p.stdout


def collect(raw):
    sites = defaultdict(list)
    scanned = {}
    for line in raw.splitlines():
        if line.startswith("SCANNED "):
            scanned = dict(sorted(json.loads(line[8:])))
        if line.startswith("EXPR "):
            site, pos = json.JSONDecoder().raw_decode(line[5:])
            for text in json.loads(line[5+pos:]):
                sites[text].append(tuple(site))
    assert scanned and sites
    return scanned, {s: sorted(v) for s, v in sorted(sites.items())}


def compare(sites):
    data, skipped = {}, {}
    for s in sites:
        try:
            data[s] = analyze(s)
        except Outside as exc:
            skipped[s] = str(exc)
    examples = {}
    for s in data:
        examples[s] = {}
        for site in sites[s]:
            examples[s].setdefault(site[:2], site)
    checks, matches, misses = Counter(), [], []
    unequal = set()
    for x, y in combinations(data, 2):
        pairs = [(u, v) for u in examples[x].values() for v in examples[y].values()
                 if u[0] != v[0]]
        if not pairs:
            continue
        a, b = data[x], data[y]
        if a["full"] != b["full"]:
            unequal.add((x, y))
        checks["pairs"] += 1
        checks["first_three"] += a["sample"] == b["sample"]
        if a["poles"] != b["poles"]:
            assert a["full"] != b["full"]
            continue
        checks["residues"] += 1
        if a["special"][0] == b["special"][0]:
            checks["with_L0"] += 1
        if a["special"] != b["special"]:
            assert a["full"] != b["full"]
            continue
        checks["with_L0_Lminus1"] += 1
        if a["full"] != b["full"]:
            misses.append([x, y])
            continue
        checks["positive"] += 1
        same0 = a["origin"] == b["origin"]
        checks["all_naturals"] += same0
        pair = max(pairs, key=lambda p: sum(u[1] == "def" for u in p))
        checks["both_definitions"] += all(u[1] == "def" for u in pair)
        matches.append(dict(left=x, right=y, examples=pair, same_at_zero=same0))
    records = {}
    for s, row in data.items():
        records[s] = dict(sources=dict(sorted(Counter(a+"."+b for a,b,_,_ in sites[s]).items())),
                          origin=row["origin"], residues={k: str(c) for k,c in row["poles"]},
                          at_zero=str(row["special"][0]), at_minus_one=str(row["special"][1]))
    baseline = compare_samples(data, unequal, len(matches))
    return dict(occurrences=sum(map(len, sites.values())), forms=len(sites), analyzed=len(data),
                classes=len({r["full"] for r in data.values()}), counts=dict(checks),
                direct_tests=baseline,
                matches=matches, false_special_matches=misses, records=records, skipped=skipped)


def compare_samples(data, unequal, equal_count):
    """Retrospectively select inputs distinguishing the known unequal pairs."""
    funcs = {s: model(ast.parse(s, mode="eval").body).f for s in data}
    witnesses = {}
    pending, prefix = unequal.copy(), {}
    for n in range(1, 257):
        values = {s: f(n) for s, f in funcs.items()}
        witnesses[n] = {(x, y) for x, y in unequal if values[x] != values[y]}
        if pending:
            pending -= witnesses[n]
            if n & (n-1) == 0 or not pending:
                prefix[n] = len(pending) + equal_count
    pending, greedy = unequal.copy(), []
    while pending:
        n = max(witnesses, key=lambda i: len(pending & witnesses[i]))
        if not pending & witnesses[n]:
            break
        pending -= witnesses[n]
        greedy.append(dict(input=n, remaining=len(pending)+equal_count))
    return dict(prefix=prefix, greedy=greedy, unresolved=sorted(pending))


def lean_text(text):
    # Input is produced exclusively by the fixed Lean operator whitelist.
    return text.replace("**", "^").replace("//", "/").replace(">>", " >>> ").replace(
        "<<", " <<< ").replace("&", " &&& ")


def sample_checks(out):
    inputs = [0] + [step["input"] for step in out["direct_tests"]["greedy"]]
    lines = []
    for s in out["records"]:
        f = model(ast.parse(s, mode="eval").body).f
        for n in inputs:
            lines.append(f"example : let n : Nat := {n}; {lean_text(s)} = {f(n)} := by decide")
    return "\n".join(lines) + "\n"


def proofs(matches):
    lines = ["-- Generated by leanast/library.py from cross-library subexpressions.",
             "namespace LibraryPairs", ""]
    for i, pair in enumerate(matches):
        x, y = map(lean_text, (pair["left"], pair["right"]))
        lhs, rhs = pair["examples"]
        lines.append(f"-- {lhs[3]}  /  {rhs[3]}")
        guard = "" if pair["same_at_zero"] else " (hn : 0 < n)"
        lines += [f"theorem pair_{i} (n : Nat){guard} : {x} = {y} := by",
                  "  first | rfl | omega | (simp <;> omega) | exact Nat.pow_two n | exact Nat.and_one_is_mod n"]
        if guard:
            lines.append(f"example : let n : Nat := 0; {x} ≠ {y} := by decide")
        lines.append(f"#print axioms pair_{i}")
        lines.append("")
    return "\n".join(lines + ["end LibraryPairs", ""])


def main():
    with tempfile.TemporaryDirectory() as tmp:
        for file in ["unit/Unit.lean", "aststudy/Patterns.lean", "leanast/Extract.lean"]:
            lean(file, tmp, True)
        scanned, sites = collect(lean("leanast/Library.lean", tmp))
        out = dict(scanned=scanned, **compare(sites))
        samples = Path(tmp, "Samples.lean")
        samples.write_text(sample_checks(out))
        lean(samples, tmp)
        content = proofs(out["matches"])
        test = Path(tmp, "Pairs.lean")
        test.write_text(content)
        lean(test, tmp)
        lean("leanast/Widths.lean", tmp, True)
        lean("leanast/Convolution.lean", tmp)
        (HERE / "Pairs.lean").write_text(content)
        (HERE / "library.json").write_text(json.dumps(out, ensure_ascii=False, indent=1)+"\n")
        print(scanned, out["counts"])


if __name__ == "__main__":
    main()
