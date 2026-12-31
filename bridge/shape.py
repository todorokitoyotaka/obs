"""Read a *shape* (period, degree, thresholds) off a one-expression program.

The shape never says which way a tie is rounded. It only uses that every usual
rounding rule rho satisfies  rho((N + 2mt)/m) = rho(N/m) + 2t  while N keeps its
sign. The answers themselves always come from running the real program.
"""

import ast
import re
from dataclasses import dataclass
from fractions import Fraction
from math import ceil, floor, gcd, inf, lcm

SAFE = 2**50          # one correctly rounded division N/m, then a rounding call
INT64 = 2**63 - 1


class Outside(Exception):
    """The program is not in the class for which a finite test is proved."""


class Split(Exception):
    def __init__(self, var, cuts):
        self.var, self.cuts = var, cuts


# ---------------------------------------------------------------- front ends

# Rounding rules whose translation law needs the sign of the argument.
SIGNED = {"trunc", "halfaway"}
CALLS = {
    "python": {"round": "halfeven", "int": "trunc", "math.floor": "floor", "math.ceil": "ceil"},
    "js": {"Math.round": "halfup", "Math.floor": "floor", "Math.ceil": "ceil", "Math.trunc": "trunc"},
    "c": {"llround": "halfaway", "floor": "floor", "ceil": "ceil", "trunc": "trunc"},
    "sqlite": {"round": "halfaway", "floor": "floor", "ceil": "ceil", "trunc": "trunc"},
}
TOKEN = re.compile(r"\s*(?:(\d+\.\d*|\d+)|([A-Za-z_][\w.]*)|(<=|>=|==|!=|[-+*/%()<>?:,=]))")


def number(text):
    value = Fraction(text)
    if value.denominator != 1:
        return ("inexact", text)
    return ("int", int(value), "." in text)


def pick(name, args):
    if name == "abs":
        return ("if", ">=", args[0], ("int", 0, False), args[0], ("neg", args[0]))
    result = args[0]
    for other in args[1:]:
        result = ("if", "<=" if name == "min" else ">=", result, other, result, other)
    return result


def parse(source, dialect):
    return _python(ast.parse(source, mode="eval").body) if dialect == "python" else _Infix(source, dialect).all()


def _python(n):
    match n:
        case ast.Constant(value=int()) if not isinstance(n.value, bool):
            return ("int", n.value, False)
        case ast.Constant(value=float()):
            return number(repr(n.value))
        case ast.Name():
            return ("var", n.id)
        case ast.UnaryOp(op=ast.USub()):
            return ("neg", _python(n.operand))
        case ast.BinOp():
            op = {ast.Add: "add", ast.Sub: "sub", ast.Mult: "mul", ast.Div: "real",
                  ast.FloorDiv: "floor", ast.Mod: "modfloor"}.get(type(n.op))
            if op:
                return (op, _python(n.left), _python(n.right))
        case ast.IfExp(test=ast.Compare(ops=[o], comparators=[r])):
            op = {ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">=", ast.Eq: "==", ast.NotEq: "!="}.get(type(o))
            if op:
                return ("if", op, _python(n.test.left), _python(r), _python(n.body), _python(n.orelse))
        case ast.Call(keywords=[]):
            name, args = ast.unparse(n.func), [_python(a) for a in n.args]
            if name in ("min", "max", "abs"):
                return pick(name, args)
            if name in CALLS["python"] and len(args) == 1:
                return ("rnd", CALLS["python"][name], args[0])
    raise Outside("unsupported syntax: " + ast.unparse(n))


class _Infix:
    """The common expression syntax of JavaScript, C and SQLite."""

    def __init__(self, source, dialect):
        self.d, self.toks, at = dialect, [], 0
        source = source.strip()
        while at < len(source):
            m = TOKEN.match(source, at)
            if not m:
                raise Outside("unsupported syntax: " + source[at:])
            self.toks.append(m.groups())
            at = m.end()
        self.toks.append((None, None, "end"))
        self.i = 0

    def sym(self, *want):
        if self.toks[self.i][2] in want:
            self.i += 1
            return self.toks[self.i-1][2]

    def need(self, s):
        if not self.sym(s):
            raise Outside(f"expected {s!r}")

    def all(self):
        value = self.ternary()
        self.need("end")
        return value

    def ternary(self):
        left = self.sum()
        op = self.sym("<", "<=", ">", ">=", "==", "!=", "=")
        if not op:
            return left
        right = self.sum()
        self.need("?")
        yes = self.ternary()
        self.need(":")
        return ("if", "==" if op == "=" else op, left, right, yes, self.ternary())

    def sum(self):
        left = self.product()
        while op := self.sym("+", "-"):
            left = ("add" if op == "+" else "sub", left, self.product())
        return left

    def product(self):
        left = self.unary()
        while op := self.sym("*", "/", "%"):
            right = self.unary()
            if op == "/":
                real = self.d == "js" or right[0] == "int" and right[2]
                left = ("real" if real else "trunc", left, right)
            else:
                left = ("mul" if op == "*" else "modtrunc", left, right)
        return left

    def unary(self):
        return ("neg", self.unary()) if self.sym("-") else self.atom()

    def atom(self):
        num, name, _ = self.toks[self.i]
        if num:
            self.i += 1
            return number(num)
        if name:
            self.i += 1
            if not self.sym("("):
                return ("var", name)
            if self.d == "sqlite" and name == "iif":
                left, op, right = self.sum(), self.sym("<", "<=", ">", ">=", "=", "!="), self.sum()
                self.need(",")
                yes = self.ternary()
                self.need(",")
                node = ("if", "==" if op == "=" else op, left, right, yes, self.ternary())
                self.need(")")
                return node
            args = [self.ternary()]
            while self.sym(","):
                args.append(self.ternary())
            self.need(")")
            short = name.removeprefix("Math.") if self.d == "js" else name
            if short in ("min", "max", "abs") and self.d != "c":
                return pick(short, args)
            if name in CALLS[self.d] and len(args) == 1:
                return ("rnd", CALLS[self.d][name], args[0])
            raise Outside("unknown function " + name)
        self.need("(")
        value = self.ternary()
        self.need(")")
        return value


# --------------------------------------------------------------------- shapes

@dataclass(frozen=True)
class Shape:
    """per[i] = (D, d, G): on each class mod D the value is a polynomial of degree
    <= d in x_i, and G divides f(x + D e_i) - f(x). env = (slopes, low, high)
    bounds f - slopes.x everywhere, so the slope is the same on every class."""
    per: tuple
    lo: object
    hi: object
    env: tuple | None


def grow(p, L):
    D, d, G = p
    return (L, d, G * (L // D) if d <= 1 else G)


def join(p, q, times=False):
    L = lcm(p[0], q[0])
    a, b = grow(p, L), grow(q, L)
    return (L, a[1] + b[1] if times else max(a[1], b[1]), gcd(a[2], b[2]))


def bound(env, cell):
    slopes, low, high = env
    for s, (a, b) in zip(slopes, cell):
        if s:
            low += s * (a if s > 0 else b)
            high += s * (b if s > 0 else a)
    return low, high


class Reader:
    def __init__(self, tree, names, dialect):
        self.tree, self.names, self.dialect = tree, names, dialect

    def shape(self, cell):
        self.cell = cell
        out = self.go(self.tree)
        return out

    def make(self, per, lo, hi, env):
        if env:
            a, b = bound(env, self.cell)
            lo = max(lo, a if a == -inf else ceil(a))      # values are integers
            hi = min(hi, b if b == inf else floor(b))
        # Integer arithmetic itself has to stay exact in the host language.
        cap = {"js": SAFE, "c": INT64, "sqlite": INT64}.get(self.dialect, inf)
        if max(-lo, hi) > cap:
            raise Outside(f"a value may exceed the exact integer range of {self.dialect}")
        return Shape(tuple(per), lo, hi, env)

    def const(self, n):
        z = (Fraction(0),) * len(self.names)
        return self.make([(1, 0, 0)] * len(z), n, n, (z, Fraction(n), Fraction(n)))

    def scale(self, f, c):
        if c == 0:
            return self.const(0)
        env = None
        if f.env:
            s, a, b = f.env
            a, b = sorted((a*c, b*c))
            env = (tuple(c*t for t in s), a, b)
        lo, hi = sorted((f.lo*c, f.hi*c))
        return self.make([(D, d, abs(c)*G) for D, d, G in f.per], lo, hi, env)

    def add(self, f, g):
        env = None
        if f.env and g.env:
            env = (tuple(a+b for a, b in zip(f.env[0], g.env[0])), f.env[1]+g.env[1], f.env[2]+g.env[2])
        return self.make(map(join, f.per, g.per), f.lo+g.lo, f.hi+g.hi, env)

    def mul(self, f, g):
        for a, b in ((f, g), (g, f)):
            if a.lo == a.hi:
                return self.scale(b, a.lo)
        ends = [0 if 0 in (a, b) else a*b for a in (f.lo, f.hi) for b in (g.lo, g.hi)]
        return self.make([join(p, q, True) for p, q in zip(f.per, g.per)], min(ends), max(ends), None)

    def decide(self, f, op):
        """Truth of `f op 0` on the whole cell, or a request to split it."""
        if op in ("<", ">="):
            answer = True if f.hi < 0 else False if f.lo >= 0 else None
            flip = op == ">="
        elif op in ("<=", ">"):
            answer = True if f.hi <= 0 else False if f.lo > 0 else None
            flip = op == ">"
        else:
            answer = True if f.lo == f.hi == 0 else False if f.lo > 0 or f.hi < 0 else None
            flip = op == "!="
        if answer is not None:
            return answer != flip
        active = [i for i, s in enumerate(f.env[0]) if s] if f.env else []
        if len(active) != 1:
            raise Outside("a branch depends on several inputs or on a nonlinear value")
        i, (slopes, low, high) = active[0], f.env
        a, b = sorted((-low/slopes[i], -high/slopes[i]))
        lo, hi = self.cell[i]
        # Beyond [a, b] the sign is constant. The window in between is run in full.
        cuts = sorted({c for c in (ceil(a), floor(b)+1) if lo < c <= hi})
        if not cuts:
            raise Outside("a branch oscillates inside its uncertainty window")
        raise Split(i, cuts)

    def rounded(self, f, m, mode, remainder=False):
        if m <= 0:
            raise Outside("the divisor must be a positive integer literal")
        if mode in SIGNED and f.lo < 0 < f.hi:
            self.decide(f, ">=")
        per = []
        for D, d, G in f.per:
            g = gcd(2*m, G)
            M = 2*m // g * (lcm(*range(1, d+1)) if d > 1 else 1)
            if remainder:
                per.append((D*M, 0, 0))
            else:
                per.append((D*M, d, 2*G // g if d <= 1 else 1))
        if remainder:
            zero = (Fraction(0),) * len(per)
            low = 0 if mode == "floor" or f.lo >= 0 else 1-m
            high = 0 if mode == "trunc" and f.hi <= 0 else m-1
            return self.make(per, low, high, (zero, Fraction(low), Fraction(high)))
        env = f.env and (tuple(s/m for s in f.env[0]), f.env[1]/m - 1, f.env[2]/m + 1)
        lo = f.lo if f.lo == -inf else floor(Fraction(f.lo)/m)
        hi = f.hi if f.hi == inf else ceil(Fraction(f.hi)/m)
        return self.make(per, lo, hi, env)

    def literal(self, n):
        if n[0] != "int":
            raise Outside(f"{n[1]} is not exact in binary" if n[0] == "inexact" else "the divisor must be a literal")
        return n[1]

    def go(self, n):
        match n[0]:
            case "var":
                i = self.names.index(n[1])
                s = tuple(Fraction(i == j) for j in range(len(self.names)))
                per = [(1, 1, 1) if i == j else (1, 0, 0) for j in range(len(s))]
                return self.make(per, *self.cell[i], (s, Fraction(0), Fraction(0)))
            case "int":
                return self.const(n[1])
            case "inexact":
                raise Outside(f"{n[1]} is not exact in binary")
            case "neg":
                return self.scale(self.go(n[1]), -1)
            case "add":
                return self.add(self.go(n[1]), self.go(n[2]))
            case "sub":
                return self.add(self.go(n[1]), self.scale(self.go(n[2]), -1))
            case "mul":
                return self.mul(self.go(n[1]), self.go(n[2]))
            case "floor" | "trunc":
                return self.rounded(self.go(n[1]), self.literal(n[2]), n[0])
            case "modfloor" | "modtrunc":
                return self.rounded(self.go(n[1]), self.literal(n[2]), n[0][3:], True)
            case "real":
                raise Outside("a fractional value is used without an immediate rounding call")
            case "rnd":
                inner = n[2]
                if inner[0] != "real":
                    return self.go(inner)
                f, m = self.go(inner[1]), self.literal(inner[2])
                if max(-f.lo, f.hi) + m > SAFE:
                    raise Outside("a floating division may exceed the proved exact range")
                return self.rounded(f, m, n[1])
            case "if":
                _, op, left, right, yes, no = n
                test = self.add(self.go(left), self.scale(self.go(right), -1))
                return self.go(yes if self.decide(test, op) else no)
        raise Outside("unsupported node " + n[0])
