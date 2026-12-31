"""Bridges between programs that run in Python, JavaScript, C and SQLite."""

import json
import platform
import random
import subprocess
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from itertools import product
from pathlib import Path

from bridge import compare
from hosts import run

N = 10**9
X = [(0, N)]
SIGNED = [(-N, N)]
SPEC = ("(110*x+50)//100", "python")
BRACKETS = ("550000 if x<=1625000 else x*40//100-100000 if x<=1800000 else x*30//100+80000 if x<=3600000 "
            "else x*20//100+440000 if x<=6600000 else x*10//100+1100000 if x<=8500000 else 1950000", "python")


def envelope(third="80000"):
    return ("Math.max(550000,Math.min(Math.floor(x*40/100)-100000,"
            f"Math.floor(x*30/100)+{third},Math.floor(x*20/100)+440000,"
            "Math.floor(x*10/100)+1100000,1950000))", "js")


CASES = [
    ("税込 四捨五入 Python→JS", SPEC, ("Math.round(x*110/100)", "js"), "x", X),
    ("税込 四捨五入 Python→C", SPEC, ("(x*110+50)/100", "c"), "x", X),
    ("税込 四捨五入 Python→SQLite", SPEC, ("round(x*110/100.0)", "sqlite"), "x", X),
    ("税込 Python の round", SPEC, ("round(x*110/100)", "python"), "x", X),
    ("返金あり Python→JS", SPEC, ("Math.round(x*110/100)", "js"), "x", SIGNED),
    ("返金あり Python→C", SPEC, ("(x*110+50)/100", "c"), "x", SIGNED),
    ("返金あり Python→SQLite", SPEC, ("round(x*110/100.0)", "sqlite"), "x", SIGNED),
    ("JS の 1.1 倍", SPEC, ("Math.round(x*1.1)", "js"), "x", X),
    ("明細ごと→請求書ごと 2行", ("(a*10)//100+(b*10)//100", "python"), ("Math.floor((a+b)*10/100)", "js"), "a b", X*2),
    ("単価×数量 総額に課税", ("(p*q*110)//100", "python"), ("p*q+Math.floor(p*q*10/100)", "js"), "p q", [(0, 10**6), (0, 10**4)]),
    ("単価×数量 単価に課税", ("(p*q*110)//100", "python"), ("q*Math.floor(p*110/100)", "js"), "p q", [(0, 10**6), (0, 10**4)]),
    ("段階式 if→min/max", BRACKETS, envelope(), "x", X),
    ("段階式 定数を1円変更", BRACKETS, envelope("80001"), "x", X),
]


def density(left, right, names, periods):
    """Both slopes agree, so the set of disagreements repeats with these periods."""
    pts = list(product(*(range(0, 2*p) for p in periods)))
    u, v = (run(s, d, names, pts) for s, d in (left, right))
    gap = {p: b - a for p, a, b in zip(pts, u, v)}
    assert all(gap[p] == gap[tuple(x % n for x, n in zip(p, periods))] for p in pts)
    cell = [gap[p] for p in product(*(range(n) for n in periods))]
    return Fraction(sum(g != 0 for g in cell), len(cell)), Fraction(sum(cell), len(cell))


def main():
    def one(case):
        label, a, b, names, box = case
        r = compare(a, b, names.split(), box)
        row = dict(label=label, left=a, right=b, box=box, verdict=r.verdict, tests=r.tests,
                   witness=r.witness, reason=r.reason, regions=len(r.cells))
        if r.verdict == "same":           # an independent look far from the tests
            rnd = random.Random(1)
            pts = [tuple(rnd.randint(lo, hi) for lo, hi in box) for _ in range(100_000)]
            u, v = (run(s, d, names.split(), pts) for s, d in (a, b))
            row["far_mismatches"] = sum(p != q for p, q in zip(u, v))
        return row

    with ThreadPoolExecutor(4) as pool:
        rows = list(pool.map(one, CASES))
    for r in rows:
        print(r["verdict"], r["tests"], r["regions"], r["witness"], r.get("far_mismatches", ""), r["label"], r["reason"])

    even = density(SPEC, CASES[3][2], ["x"], [20])
    lines = density(CASES[8][1], CASES[8][2], ["a", "b"], [10, 10])
    # Same count for more lines: a bill differs when the residues carry.
    carry, dist = {}, [1]
    for n in range(1, 11):
        dist = [sum(dist[k-r] for r in range(10) if 0 <= k-r < len(dist)) for k in range(9*n+1)]
        carry[n] = (Fraction(sum(dist[10:]), 10**n),
                    sum((Fraction(w * (k // 10), 10**n) for k, w in enumerate(dist)), Fraction(0)))
    assert carry[2] == lines

    # Ties and their neighbours just under the proved float limit.
    top = (2**50 - 100) // 110
    edge = [(x,) for x in range(top - 20_000, top + 1)]
    want = run(*SPEC, ["x"], edge)
    edges = {f"{d}: {s}": sum(p != q for p, q in zip(want, run(s, d, ["x"], edge)))
             for s, d in [("Math.round(x*110/100)", "js"), ("round(x*110/100.0)", "sqlite"), ("llround(x*110/100.0)", "c")]}

    # Outside the class: search for a counterexample, without claiming a proof.
    scan = [(x,) for x in range(1_000_001)]
    base = {k: run(s, "python", ["x"], scan) for k, s in
            {"round": SPEC[0], "ceil": "-((-110*x)//100)", "floor": "110*x//100", "round115": "(115*x+50)//100"}.items()}
    floats = {}
    for key, js in {"round": "Math.round(x*1.1)", "ceil": "Math.ceil(x*1.1)", "floor": "Math.floor(x*1.1)", "round115": "Math.round(x*1.15)"}.items():
        got = run(js, "js", ["x"], scan)
        bad = [(x[0], p, q) for x, p, q in zip(scan, base[key], got) if p != q]
        floats[js] = dict(range="0..1000000", mismatches=len(bad), first=bad[:1])

    result = dict(
        versions=dict(python=platform.python_version(),
                      node=subprocess.run(["node", "-v"], capture_output=True, text=True).stdout.strip(),
                      sqlite=__import__("sqlite3").sqlite_version),
        cases=rows,
        half_even=dict(density=str(even[0]), mean_gap=str(even[1])),
        invoice={n: dict(density=float(d), mean_gap=float(g)) for n, (d, g) in carry.items()},
        float_edge=edges, float_literals=floats)
    Path(__file__).with_name("results.json").write_text(json.dumps(result, ensure_ascii=False, indent=1) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k != "cases"}, ensure_ascii=False, indent=1))


if __name__ == "__main__":
    main()
