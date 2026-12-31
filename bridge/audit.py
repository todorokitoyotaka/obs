"""Try to break the checker: random programs, far inputs, real runtimes.

Each seed block is independent. `python3 -B audit.py` runs four in parallel,
then repeats it with three deliberately broken checkers.
"""

import json
import random
import sys
from concurrent.futures import ProcessPoolExecutor

from bridge import compare
from hosts import run

HI = 10**12


def expression(r, names, depth):
    if depth == 0 or r.random() < .12:
        return r.choice(names) if r.random() < .8 else str(r.randint(0, 30))
    e = lambda: expression(r, names, depth-1)
    m, c = r.choice([2, 3, 4, 5, 6, 8, 10, 12]), r.randint(2, 12)
    k = r.randrange(9)
    if k == 0:
        return f"({e()}+{e()})"
    if k == 1:
        return f"({e()}-{e()})"
    if k == 2:
        return f"({c}*{e()})"
    if k in (3, 4):
        return f"({e()}//{m})"
    if k == 5:
        return f"({e()}%{m})"
    if k == 6:
        return r.choice(["round", "int", "math.ceil", "math.floor"]) + f"(({e()})/{m})"
    if k == 7 and len(names) == 1:
        return f"({e()} if {names[0]}<{r.randint(1, 5000)} else {e()})"
    if k == 7:
        return f"({e()}*{e()})"
    return f"{r.choice(['min', 'max'])}({e()},{e()})"


def mutate(r, s, names):
    """An identity rewrite, a realistic mistake, or a rare planted defect."""
    k = r.randrange(14)
    if k == 13:                                 # slope differs, first shows at the last test
        return f"({s})+{names[0]}//{r.choice([7, 20, 60, 360])}"
    if k >= 11:                                 # right for one sign of the input only
        swap = r.choice(["math.ceil(", "math.floor("])
        return s.replace("int(", swap, 1) if "int(" in s else f"({s})+int({names[0]}/7)-{swap}{names[0]}/7)"
    if k >= 9:                                  # wrong on one residue class only
        L = r.choice([7, 20, 60, 97, 360, 1000])
        return f"({s})+({names[0]}%{L})//{L-1}"
    if k >= 7:                                  # wrong beyond a threshold only
        return f"({s})+(1 if {names[0]}>{r.randint(100, 10**5)} else 0)"
    m = r.choice([2, 3, 5, 10])
    if k == 0:
        return f"({m}*({s})//{m})"
    if k == 1:
        return f"(({s})//{m}*{m}+({s})%{m})"
    if k == 2:
        return f"round(({s})/{m})+(({s})-round(({s})/{m}))"
    pairs = [("round(", "math.floor("), ("math.ceil(", "math.floor("), ("int(", "math.floor("), ("min(", "max("), ("<", "<=")]
    old, new = pairs[k-3] if k-3 < len(pairs) else pairs[0]
    if old in s:
        return s.replace(old, new, 1)
    return f"(({s})+1)//1-1"


def block(seed, count=2500):
    r = random.Random(seed)
    out = dict(pairs=0, same=0, different=0, outside=0, far_checks=0, false_same=0,
               missed_by_100_random=0, max_tests=0)
    while out["pairs"] < count:
        names = ("x",) if r.random() < .6 else ("x", "y")
        a = expression(r, names, r.randint(1, 4))
        b = mutate(r, a, names)
        box = [(r.choice([0, 1, -HI]), HI) if len(names) == 1 else (0, 10**6) for _ in names]
        out["pairs"] += 1
        res = compare((a, "python"), (b, "python"), names, box)
        out[res.verdict] += 1
        out["max_tests"] = max(out["max_tests"], res.tests)
        if res.verdict == "outside":
            continue
        near = [tuple(lo + r.randrange(20_000) for lo, _ in box) for _ in range(300)]
        zero = [tuple(max(lo, min(hi, r.randint(-6000, 6000))) for lo, hi in box) for _ in range(300)]
        far = [tuple(r.randint(lo, hi) for lo, hi in box) for _ in range(400)]
        if res.verdict == "same":
            pts = near + zero + far
            u, v = (run(s, "python", names, pts) for s in (a, b))
            out["far_checks"] += len(pts)
            if u != v:
                out["false_same"] += 1
                if seed != 99:
                    print("FALSE SAME", seed, a, "|", b, box, file=sys.stderr)
        else:
            u, v = (run(s, "python", names, far[:100]) for s in (a, b))
            out["missed_by_100_random"] += u == v
    return out


def sabotaged(kind):
    """The audit must notice a checker whose bound is slightly too small."""
    import bridge
    import shape
    real_axis, real_round = bridge.axis, shape.Reader.rounded
    if kind == "under half the tests":
        bridge.axis = lambda p, q, u, a, b: max(1, real_axis(p, q, u, a, b)//2 - 1)
    elif kind == "no sign split":
        shape.SIGNED = set()
    elif kind == "period m instead of 2m":
        def rounded(self, f, m, mode, remainder=False):
            out = real_round(self, f, m, mode, remainder)
            per = tuple((D//2 if D % 2 == 0 and D > p[0] else D, d, G) for (D, d, G), p in zip(out.per, f.per))
            return shape.Shape(per, out.lo, out.hi, out.env)
        shape.Reader.rounded = rounded
    return block(99, 2500)["false_same"]


CONTROLS = ["under half the tests", "no sign split", "period m instead of 2m"]


def main():
    with ProcessPoolExecutor(4, max_tasks_per_child=1) as pool:
        first = [pool.submit(block, s) for s in range(4)]
        second = [pool.submit(sabotaged, k) for k in CONTROLS]
        blocks = [f.result() for f in first]
        controls = {k: f.result() for k, f in zip(CONTROLS, second)}
    total = {k: (max if k == "max_tests" else sum)(b[k] for b in blocks) for k in blocks[0]}
    total["false_same_of_sabotaged_checkers"] = controls
    print(json.dumps(total, indent=1))
    return total


if __name__ == "__main__":
    main()
