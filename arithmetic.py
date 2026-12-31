"""Translate a polynomial Python return expression to a closed SKI term."""

import ast
import inspect
from dataclasses import dataclass
from itertools import combinations, count, islice
from textwrap import dedent

from ski import Term


def gate(a, b, c):
    """Term for M a b c, where M(a,b,c) = a*b - c."""
    return ((("M", a), b), c)


ONE = "unit"
ZERO = gate(ONE, ONE, ONE)


def lower(node, names, quotients=None):
    if isinstance(node, ast.Name) and node.id in names:
        return names[node.id]
    if isinstance(node, ast.Constant) and type(node.value) is int:
        # Append binary digits using two = 1 - (-1).
        two = gate(ONE, ONE, gate(ZERO, ONE, ONE))
        out = ZERO if node.value == 0 else ONE
        for bit in bin(node.value)[3:]:
            out = gate(out, two, ZERO if bit == "0" else gate(ZERO, ONE, ONE))
        return out
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        return gate(ZERO, ONE, lower(node.operand, names, quotients))
    if isinstance(node, ast.BinOp):
        a = lower(node.left, names, quotients)
        if quotients is not None and isinstance(node.op, (ast.FloorDiv, ast.Mod)):
            if not (isinstance(node.right, ast.Constant)
                    and type(node.right.value) is int and node.right.value > 0):
                raise ValueError("Expected a positive literal divisor")
            d = node.right.value
            quotient = (quotients.setdefault(d, f"div{d}"), a)
            if isinstance(node.op, ast.FloorDiv):
                return quotient
            # x % d = x - d * (x // d), including for negative x.
            return gate(a, ONE, gate(lower(node.right, names), quotient, ZERO))
        b = lower(node.right, names, quotients)
        if isinstance(node.op, ast.Mult):
            return gate(a, b, ZERO)
        if isinstance(node.op, ast.Sub):
            return gate(a, ONE, b)
        if isinstance(node.op, ast.Add):
            return gate(a, ONE, gate(ZERO, ONE, b))
    raise ValueError(f"Outside the polynomial fragment: {ast.unparse(node)}")


def occurs(x, t):
    return t == x if isinstance(t, str) else occurs(x, t[0]) or occurs(x, t[1])


def abstract(x, t):
    if t == x:
        return "I"
    if not occurs(x, t):
        return ("K", t)
    f, a = t
    if a == x and not occurs(x, f):
        return f
    return (("S", abstract(x, f)), abstract(x, a))


def interpret(t):
    # These compiler-generated simply typed terms terminate under eager evaluation.
    if t == "S":
        return lambda f: lambda g: lambda x: f(x)(g(x))
    if t == "K":
        return lambda x: lambda y: x
    if t == "I":
        return lambda x: x
    return interpret(t[0])(interpret(t[1]))


@dataclass(frozen=True)
class Program:
    term: Term
    arity: int

    def bind(self, modulus=None):
        if modulus is not None and modulus < 1:
            raise ValueError("Expected positive modulus")
        reduce_value = (lambda v: v) if modulus is None else (lambda v: v % modulus)
        m = lambda a: lambda b: lambda c: reduce_value(a * b - c)
        fn = interpret(self.term)(m)(reduce_value(1))

        def run(*args):
            if len(args) != self.arity:
                raise TypeError(f"Expected {self.arity} arguments")
            value = fn
            for arg in args:
                value = value(reduce_value(arg))
            return value

        return run


def compile_expression(fn, *, allow_division=False):
    """Abstract M, one, any constant division operations, then the inputs."""
    tree = ast.parse(dedent(inspect.getsource(fn)))
    definition, = tree.body
    if not isinstance(definition, ast.FunctionDef) or definition.decorator_list:
        raise ValueError("Expected a plain function definition")
    args = definition.args
    if args.vararg or args.kwarg or args.kwonlyargs or args.defaults:
        raise ValueError("Only required positional parameters are supported")
    if len(definition.body) != 1 or not isinstance(definition.body[0], ast.Return):
        raise ValueError("Expected a single return expression")
    params = args.posonlyargs + args.args
    names = {a.arg: f"arg{i}" for i, a in enumerate(params)}
    quotients = {}
    term = lower(definition.body[0].value, names, quotients if allow_division else None)
    for var in reversed(["M", ONE, *quotients.values(), *names.values()]):
        term = abstract(var, term)
    return term, len(params), tuple(quotients)


def compile_poly(fn):
    """Accept a named, source-backed function with a single polynomial return."""
    term, arity, _ = compile_expression(fn)
    return Program(term, arity)


def witnesses(width):
    """Enumerate N^width by sum, so every tuple is eventually reached."""
    for total in count():
        for cuts in combinations(range(total + width - 1), width - 1):
            limits = (-1, *cuts, total + width - 1)
            yield tuple(b - a - 1 for a, b in zip(limits, limits[1:]))


def search(program, inputs, budget):
    """Return (output, witnesses...) for the first integer zero, or None at cutoff."""
    width = program.arity - len(inputs)
    if width < 1:
        raise ValueError("Need at least one unknown")
    fn = program.bind()
    return next((row for row in islice(witnesses(width), budget)
                 if fn(*inputs, *row) == 0), None)
