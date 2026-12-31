"""Census of actual Python expression subtrees at the pre-study Obs revision."""

import ast
import copy
import json
import subprocess
import sys
from collections import Counter, defaultdict
from itertools import combinations
from math import lcm
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "lfun"))
from lfun import from_source, reduce_character
from unit import op

REV = "fee4fb5cb4636625b5bfbc5fa0fb18089f91c622"


def sources():
    def git(*args):
        return subprocess.check_output(["git", *args], cwd=ROOT, text=True)
    for name in git("ls-tree", "-r", "--name-only", REV).splitlines():
        if name.endswith(".py"):
            yield name, git("show", f"{REV}:{name}")


class Rename(ast.NodeTransformer):
    def visit_Name(self, node):
        return ast.Name("n", ast.Load())


def normalized(node):
    names = set()
    for v in ast.walk(node):
        if isinstance(v, ast.Name):
            names.add(v.id)
        elif isinstance(v, ast.Constant):
            if type(v.value) is not int:
                return None
        elif not isinstance(v, (ast.BinOp, ast.UnaryOp, ast.unaryop, ast.operator, ast.Load)):
            return None
    if len(names) == 1:
        return ast.unparse(Rename().visit(copy.deepcopy(node)))


def lower(node):
    """Translate only this integer grammar to the previous shape reader."""
    if isinstance(node, ast.Name) and node.id == "n":
        return "n"
    if isinstance(node, ast.Constant) and type(node.value) is int:
        return str(node.value)
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        return f"(-{lower(node.operand)})"
    if isinstance(node, ast.BinOp):
        a, b = lower(node.left), lower(node.right)
        sign = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*"}.get(type(node.op))
        if sign:
            return f"({a}{sign}{b})"
        if isinstance(node.right, ast.Constant):
            m = node.right.value
            if isinstance(node.op, ast.Pow) and 1 <= m <= 8:
                return "(" + "*".join([a]*m) + ")"
            if isinstance(node.op, ast.RShift) and 0 <= m <= 8:
                return f"({a}//{2**m})"
            if isinstance(node.op, ast.BitAnd) and 0 <= m <= 255 and (m & (m+1)) == 0:
                return f"({a}%{m+1})"
            if isinstance(node.op, (ast.FloorDiv, ast.Mod)) and 1 <= m <= 256:
                return f"({a}{'//' if isinstance(node.op, ast.FloorDiv) else '%'}{b})"
    raise ValueError("outside the integer grammar")


def signature(series):
    """Minimal repeating list of polynomials in n, indexed starting with n=1."""
    assert not series.finite
    rows = [[] for _ in range(series.D)]
    for (k, r), c in sorted(series.coef.items()):
        if c:
            rows[r-1].append((k, c))
    for d in range(1, series.D+1):
        if series.D % d == 0 and rows == rows[:d] * (series.D//d):
            return tuple(map(tuple, rows[:d]))


def census():
    locations = defaultdict(list)
    files = operators = 0
    for name, src in sources():
        files += 1
        for node in ast.walk(ast.parse(src)):
            if isinstance(node, (ast.BinOp, ast.UnaryOp)):
                operators += 1
                key = normalized(node)
                if key:
                    locations[key].append(f"{name}:{node.lineno}:{node.col_offset+1}")
    return files, operators, locations


def compare_all(entries):
    """Check every distinct pair. Record the first positive witness for unequal pairs."""
    witnesses = Counter()
    collisions = []
    equal = 0
    for (a, (f, ka)), (b, (g, kb)) in combinations(entries.items(), 2):
        if ka == kb:
            equal += 1
            continue
        # Sequences in this corpus have small periods and degrees. If they
        # differ, one of the D*(d+1) consecutive values must distinguish them.
        D = lcm(len(ka), len(kb))
        d = max(k for s in (f, g) for k, r in s.coef)
        first = next(n for n in range(1, D*(d+1)+1) if f.term(n) != g.term(n))
        witnesses[first] += 1
        if all(f.residue(k) == g.residue(k) for k in range(d+1)) and f.at(0) == g.at(0):
            collisions.append(dict(left=a, right=b, n=first, values=[int(f.term(first)), int(g.term(first))],
                                   at_minus_one=[str(f.at(1)), str(g.at(1))]))
    return dict(equal=equal, different=sum(witnesses.values()),
                first_witness_histogram=dict(sorted(witnesses.items())),
                same_residues_and_at_zero=collisions)


def main():
    files, operators, locations = census()
    classes, excluded, entries = defaultdict(list), [], {}
    counts = Counter({name: len(sites) for name, sites in locations.items()})
    for name in sorted(counts, key=lambda k: (-counts[k], k)):
        node = ast.parse(name, mode="eval").body
        try:
            source = lower(node)
        except ValueError:
            excluded.append(name)
            continue
        series = from_source(source)
        key = signature(series)
        # Cross-check the original operator syntax, independently of lowering.
        # normalized + lower accepted only n, integer literals and arithmetic.
        original = compile(ast.Expression(node), "<arithmetic>", "eval")
        for n in [*range(1, 65), 255, 256, 257, 10007]:
            assert eval(original, {"__builtins__": {}}, {"n": n}) == series.term(n), (name, n)
        entries[name] = series, key
        classes[key].append(name)

    groups = []
    for key, names in classes.items():
        first = entries[names[0]][0]
        degrees = sorted({k for k, r in first.coef})
        group = dict(expressions=names, occurrences=sum(counts[n] for n in names),
                     period=len(key), degree=max(degrees, default=None),
                     residues={k+1: str(first.residue(k)) for k in degrees if first.residue(k)},
                     at_zero=str(first.at(0)), at_minus_one=str(first.at(1)))
        if len(names) > 1:
            group["polynomials"] = [{k: str(c) for k, c in row} for row in key]
        groups.append(group)

    # Coefficients of zeta(s) * (1-2^-s)/(1-2^(1-s)), expanded locally at 2.
    lowbit = [1] * 10001
    for j in range(1, len(lowbit).bit_length()):
        for m in range(2**j, len(lowbit), 2**j):
            lowbit[m] += 2**(j-1)
    for n in range(1, 10001):
        odd, v = n, 0
        while odd % 2 == 0:
            v += 1
            odd //= 2
        assert op(v, (odd-1)//2) == n and n & -n == 2**v == lowbit[n]
        assert 1 << n == op(n, 0) == 2**n
    parity = reduce_character([0, 1])
    assert parity["period_proved"] and parity["repeats"] and parity["values"] == [0, 1]
    assert any({"n & 1", "n % 2"} <= set(g["expressions"]) for g in groups)
    assert any({"(110 * n + 50) // 100", "(11 * n + 5) // 10", "n + (n + 5) // 10"}
               <= set(g["expressions"]) for g in groups)

    summary = dict(revision=REV, files=files, operator_nodes=operators,
                   candidates=sum(counts.values()), distinct=len(counts),
                   covered=sum(g["occurrences"] for g in groups), formulas=len(counts)-len(excluded),
                   classes=len(groups), shared_classes=sum(len(g["expressions"]) > 1 for g in groups))
    pairs = compare_all(entries)
    assert pairs["equal"] + pairs["different"] == len(entries)*(len(entries)-1)//2
    assert all(c["at_minus_one"][0] != c["at_minus_one"][1]
               for c in pairs["same_residues_and_at_zero"])
    print(pairs)
    out = dict(summary=summary, groups=groups, outside_grammar=excluded, pairs=pairs,
               parity=parity, locations=dict(sorted(locations.items())))
    (HERE / "results.json").write_text(json.dumps(out, indent=1, ensure_ascii=False)+"\n")
    print(summary, parity)
    for g in groups:
        if len(g["expressions"]) > 1:
            print(g["expressions"], g["occurrences"], g["period"], g["residues"])
    print("Outside", excluded)


if __name__ == "__main__":
    main()
