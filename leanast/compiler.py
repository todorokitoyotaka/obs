"""Compile a small Nat expression grammar to Unit2's one-operation trees.

Input and output are Scott numerals. All arithmetic at run time is by the
two Unit2 reduction rules, including division by a positive literal.
"""

import ast
import sys
from functools import lru_cache
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "unit"))
from unit import Node, Run, SUC, ap, app, closed, fn, lam, num, read


def fix(body):
    # body receives self first, followed by its ordinary arguments.
    w = closed(lam(0, ap(body, ap(0, 0))))
    return Node(w, w)


# x z s = z for zero, s p for x = p+1. Index 0 is self, 1 is x, 2 is y.
ADD = fix(fn(3, ap(1, 2, lam(3, ap(SUC, ap(0, 3, 2))))))
MUL = fix(fn(3, ap(1, num(0), lam(3, ap(ADD, 2, ap(0, 3, 2))))))


@lru_cache(None)
def divide(d, remainder):
    # State i consumes the next successor if present. After d successors
    # restart on the tail, incrementing the result only for the quotient.
    if not 1 <= d <= 256:
        raise ValueError(d)
    again = ap(0, 1)
    step = fn(2, again if remainder else ap(SUC, again))
    for i in reversed(range(d)):
        step = fn(2, ap(1, num(i if remainder else 0), ap(step, 0)))
    return fix(step)


def translate(t):
    if isinstance(t, ast.Name) and t.id == 'n':
        return 0  # free variable, not the numeral zero
    if isinstance(t, ast.Constant) and type(t.value) is int and 0 <= t.value <= 256:
        return num(t.value)
    if isinstance(t, ast.BinOp):
        x = translate(t.left)
        if isinstance(t.op, (ast.Add, ast.Mult)):
            return ap(ADD if isinstance(t.op, ast.Add) else MUL, x, translate(t.right))
        if isinstance(t.right, ast.Constant) and type(t.right.value) is int:
            m = t.right.value
            if isinstance(t.op, ast.Pow) and 0 <= m <= 4:
                result = num(1)
                for _ in range(m):
                    result = ap(MUL, x, result)
                return result
            if isinstance(t.op, ast.RShift) and 0 <= m <= 8:
                return ap(divide(2**m, False), x)
            if isinstance(t.op, ast.BitAnd) and 0 <= m <= 255 and (m & (m+1)) == 0:
                return ap(divide(m+1, True), x)
            if isinstance(t.op, (ast.FloorDiv, ast.Mod)):
                return ap(divide(m, isinstance(t.op, ast.Mod)), x)
    raise ValueError(ast.unparse(t))


def compile_nat(text):
    return fn(1, translate(ast.parse(text, mode="eval").body))


def run(program, n):
    r = Run(limit=2_000_000)
    value = read(r, app(program, num(n)))
    return value, r.steps
