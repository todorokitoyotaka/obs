"""Decide whether two programs agree on a whole integer box by a finite test."""

from dataclasses import dataclass, field
from itertools import product
from math import inf, lcm, prod

from hosts import run
from shape import Outside, Reader, Split, parse

LIMIT = 2_000_000


@dataclass
class Result:
    verdict: str                       # same | different | outside
    tests: int = 0
    witness: tuple | None = None       # (input, left, right)
    reason: str = ""
    cells: list = field(default_factory=list)


def axis(p, q, uniform, lo, hi):
    """Number of consecutive values that settles one coordinate."""
    D, d = lcm(p[0], q[0]), max(p[1], q[1])
    need = D + 1 if uniform and d == 1 else D * (d + 1)
    return min(need, hi - lo + 1)


def size(cell):
    return prod(b - a + 1 for a, b in cell)


def plan(left, right, names, box):
    """Boxes to run. Agreement on all of them implies agreement on `box`."""
    readers = [Reader(parse(s, d), list(names), d) for s, d in (left, right)]
    todo, done = [tuple(box)], []
    while todo:
        cell = todo.pop()
        try:
            f, g = (r.shape(cell) for r in readers)
        except Split as s:
            a, b = cell[s.var]
            edges = [a, *s.cuts, b+1]
            todo += [cell[:s.var] + ((u, v-1),) + cell[s.var+1:] for u, v in zip(edges, edges[1:])]
            continue
        except Outside:
            if size(cell) <= 20_000:
                done.append(cell)
                continue
            raise
        uniform = bool(f.env and g.env)
        done.append(tuple((a, a - 1 + axis(p, q, uniform, a, b))
                          for p, q, (a, b) in zip(f.per, g.per, cell)))
    return sorted(done)


def compare(left, right, names, box):
    """left/right = (source, dialect). box = one (low, high) per name."""
    if any(a == -inf for a, _ in box):
        raise ValueError("Each input needs a finite lower end")
    try:
        cells = plan(left, right, names, box)
    except Outside as e:
        return Result("outside", reason=str(e))
    total = sum(map(size, cells))
    if total > LIMIT:
        return Result("outside", reason=f"{total} tests needed", cells=cells)
    points = [p for c in cells for p in product(*(range(a, b+1) for a, b in c))]
    a, b = (run(s, d, names, points) for s, d in (left, right))
    for p, u, v in zip(points, a, b):
        if u != v:
            return Result("different", total, (p, u, v), cells=cells)
    return Result("same", total, cells=cells)
