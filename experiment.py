"""Run the finite Obs experiment with the Python standard library."""

import csv
from collections import Counter
from fractions import Fraction
from functools import cache
from pathlib import Path

from ski import Term, graph, tree

FUEL = 128
HERE = Path(__file__).resolve().parent
D = (("S", "I"), "I")
PROGRAMS = {"IK": ("I", "K"), "KI": ("K", "I"),
            "I": "I", "SKK": (("S", "K"), "K"), "SII": D}


@cache
def terms(n: int) -> tuple[Term, ...]:
    if n == 1:
        return ("S", "K", "I")
    return tuple((x, y) for i in range(1, n)
                 for x in terms(i) for y in terms(n - i))


def first_leaf(term):
    while isinstance(term, tuple):
        term = term[0]
    return term


def show(term):
    if isinstance(term, str):
        return term
    return f"({show(term[0])} {show(term[1])})"


def probes(limit):
    for n in range(2, limit + 1):
        # Splitting a tree at the root enumerates ordered pairs exactly once.
        for x, y in terms(n):
            a, b = first_leaf(x), first_leaf(y)
            yield n, x, y, int(a == "I") - int(b == "I"), int(a == "K") - int(b == "K")


def accumulate(bins, key, wi, wk):
    count, di, dk = bins.get(key, (0, 0, 0))
    bins[key] = count + 1, di + wi, dk + wk


def distinguish():
    inputs = list(probes(4))
    groups = {name: set() for name in ("plain", "signed", "pointwise",
                                      "plain+steps", "signed+steps", "pointwise+steps")}
    for size in range(1, 6):
        for p in terms(size):
            bins, timed, outputs = {}, {}, []
            for n, x, y, wi, wk in inputs:
                obs = graph(((p, x), y), FUEL)
                outputs.append(obs)
                accumulate(bins, (n, obs.head), wi, wk)
                accumulate(timed, (n, obs), wi, wk)
            for suffix, counts in (("", bins), ("+steps", timed)):
                groups["plain" + suffix].add(tuple(sorted((k, v[0]) for k, v in counts.items())))
                groups["signed" + suffix].add(tuple(sorted(counts.items())))
            groups["pointwise"].add(tuple(o.head for o in outputs))
            groups["pointwise+steps"].add(tuple(outputs))
        if size >= 4:
            print("programs", sum(len(terms(i)) for i in range(1, size + 1)), "pairs", len(inputs))
            print("profiles including cut", {k: len(v) for k, v in groups.items()})


def survey(writer):
    inputs = list(probes(6))
    print("pairs by size", dict(Counter(r[0] for r in inputs)))
    for name, p in PROGRAMS.items():
        bins, paired, followup = {}, Counter(), Counter()
        for n, x, y, wi, wk in inputs:
            term = ((p, x), y)
            a, b = tree(term, FUEL), graph(term, FUEL)
            for backend, obs in (("tree", a), ("graph", b)):
                accumulate(bins, (backend, n, obs.head, obs.steps), wi, wk)
            if "cut" in (a.head, b.head):
                paired["both_cut" if a.head == b.head else
                       "tree_cut" if a.head == "cut" else "graph_cut"] += 1
                longer_a, longer_b = tree(term, 512), graph(term, 512)
                followup[(longer_a.head, longer_b.head)] += 1
                if a.head == "cut" and b.head != "cut":
                    if longer_a.head == "cut":
                        print("beyond 512", name, show(x), show(y), b, tree(term, 100_000))
                    elif longer_a.head == b.head:
                        followup["tree_catches_up"] += 1
            else:
                paired["same_head" if a.head == b.head else "different_head"] += 1
                paired["tree_steps"] += a.steps
                paired["graph_steps"] += b.steps
                if a.steps != b.steps:
                    paired["graph_less" if a.steps > b.steps else "tree_less"] += 1
        total = [Fraction(0), Fraction(0), Fraction(0)]
        for key, counts in sorted(bins.items()):
            backend, n, head, steps = key
            size = len(terms(n))
            writer.writerow((name, *key, size, *counts))
            if backend == "graph" and head == "I0":
                for i, c in enumerate(counts):
                    total[i] += Fraction(c, size * n**2)
        print(name, dict(paired), "I0 at s=2 z=1", *(f"{float(x):.8f}" for x in total))
        if followup:
            print("retry at 512", dict(followup))


def repeated_duplication():
    t = "I"
    for depth in range(17):
        if depth in (1, 4, 8, 12, 16):
            print("depth", depth, "tree", tree(t, 300_000), "graph", graph(t, 300_000))
        t = (D, t)


if __name__ == "__main__":
    distinguish()
    with (HERE / "coefficients.csv").open("w", newline="", encoding="utf-8") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(("program", "backend", "n", "head", "steps", "pairs",
                         "count", "delta_I", "delta_K"))
        survey(writer)
    repeated_duplication()
