"""L_f(s) = sum_{n>=1} f(n) n^-s for programs f, from finitely many values.

If f(Dq+r) is a polynomial in q on each class, the series is a finite sum of
Hurwitz zeta functions. That gives the continuation, the poles and the exact
rational values at 0, -1, -2, ...
"""

import cmath
import math
import sys
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from math import comb, gcd, inf
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "bridge"), str(HERE.parent / "unit")]

from hosts import run as host  # noqa: E402
from shape import Reader, Split, parse  # noqa: E402
from unit import ZERO, Node, Run, SUC, ap, closed, code, fn, follow, lam, num, tree  # noqa: E402


# ----------------------------------------------------------- special functions

@lru_cache(None)
def bernoulli(n):
    if n == 0:
        return Fraction(1)
    return -sum(comb(n+1, k) * bernoulli(k) for k in range(n)) / (n+1)


def bernoulli_poly(n, x):
    return sum(comb(n, k) * bernoulli(k) * x**(n-k) for k in range(n+1))


def hurwitz(s, a):
    """Euler-Maclaurin; valid for every complex s except 1."""
    N = 24 + int(abs(s))
    w = N + a
    total = sum((k + a) ** -s for k in range(N)) + w**(1-s) / (s-1) + w**-s / 2
    term = s * w**(-s-1)
    for j in range(1, 15):
        total += float(bernoulli(2*j)) / math.factorial(2*j) * term
        term *= (s + 2*j - 1) * (s + 2*j) / w**2
    return total


def gamma(z):
    g = [0.99999999999980993, 676.5203681218851, -1259.1392167224028, 771.32342877765313,
         -176.61502916214059, 12.507343278686905, -0.13857109526572012, 9.9843695780195716e-6, 1.5056327351493116e-7]
    if z.real < 0.5:
        return cmath.pi / (cmath.sin(cmath.pi*z) * gamma(1-z))
    z -= 1
    t = z + 7.5
    return cmath.sqrt(2*cmath.pi) * t**(z+0.5) * cmath.exp(-t) * (g[0] + sum(c/(z+i) for i, c in enumerate(g) if i))


# ----------------------------------------------------------------- the series

@dataclass
class Series:
    D: int
    coef: dict          # (k, r) -> c, meaning f(n) = sum_k c n^k for n = r mod D, r = 1..D
    finite: dict        # n -> correction for small n
    tests: int = 0

    def __call__(self, s):
        s = complex(s)
        for k in {k for k, _ in self.coef}:
            if abs(s - k - 1) < 0.05:   # the mean over a circle avoids cancelling poles
                if self.residue(k):
                    raise ZeroDivisionError("pole")
                return sum(self(s + 0.3*cmath.exp(2j*cmath.pi*(j+.5)/32)) for j in range(32)) / 32
        total = sum(float(c) * self.D**(k-s) * hurwitz(s-k, r/self.D) for (k, r), c in self.coef.items())
        return total + sum(float(c) * n**-s for n, c in self.finite.items())

    def residue(self, k):
        """Residue at s = k+1: the mean of the n^k coefficients."""
        return sum((c for (j, _), c in self.coef.items() if j == k), Fraction(0)) / self.D

    def at(self, m):
        """Exact value at s = -m, m >= 0."""
        out = sum((Fraction(c) * n**m for n, c in self.finite.items()), Fraction(0))
        for (k, r), c in self.coef.items():
            e = k + m
            out -= c * Fraction(self.D)**e * bernoulli_poly(e+1, Fraction(r, self.D)) / (e+1)
        return out

    def term(self, n):
        r = (n-1) % self.D + 1
        return sum((c * n**k for (k, q), c in self.coef.items() if q == r), Fraction(0)) + self.finite.get(n, 0)

    def periodic(self):
        """The smallest period and its values at 1..D, or None."""
        if self.finite or any(k for k, _ in self.coef):
            return None
        v = [self.coef.get((0, r), Fraction(0)) for r in range(1, self.D+1)]
        for d in range(1, self.D+1):
            if self.D % d == 0 and all(v[i] == v[i % d] for i in range(self.D)):
                return v[:d]


def interpolate(xs, ys):
    """Exact coefficients of the polynomial through the points."""
    out = [Fraction(0)] * len(xs)
    for i, x in enumerate(xs):
        basis, scale = [Fraction(1)], Fraction(ys[i])
        for j, z in enumerate(xs):
            if i != j:
                basis = [(basis[k-1] if k else 0) - z * (basis[k] if k < len(basis) else 0) for k in range(len(basis)+1)]
                scale /= x - z
        out = [a + scale*b for a, b in zip(out, basis)]
    return out


def from_values(f, D, d, start=1):
    """f must satisfy the (D, d) law from `start` on. Uses D(d+1) values there."""
    xs = list(range(start, start + D*(d+1)))
    ys = f(xs)
    coef = {}
    for i in range(D):
        for k, c in enumerate(interpolate(xs[i::D], ys[i::D])):
            if c:
                coef[k, (xs[i]-1) % D + 1] = c
    out = Series(D, coef, {}, len(xs) + start - 1)
    small = list(range(1, start))
    if small:
        out.finite = {n: v - out.term(n) for n, v in zip(small, f(small)) if v != out.term(n)}
    return out


def from_source(source):
    """Read the shape of a Python expression in n, then run it."""
    reader, cells, final = Reader(parse(source, "python"), ["n"], "python"), [((1, inf),)], None
    while cells:
        cell = cells.pop()
        a, b = cell[0]
        if b < inf:
            continue
        try:
            D, d, _ = reader.shape(cell).per[0]
            final = (a, D, d)
        except Split as s:
            cells.append(((max(s.cuts), inf),))
    start, D, d = final
    return from_values(lambda xs: host(source, "python", ["n"], [(x,) for x in xs]), D, d, start)


# ------------------------------------------------------- values by reduction

CODES = {0: 0, 1: 1, -1: 3}             # three normal forms standing for signs


def chain_program(values):
    """The number C of `Unit.chain` for a list of signs at n = 0..D-1."""
    C = tree(24)
    for v in reversed(values):
        C = fn(2, ap(1, tree(CODES[v]), ap(C, 0)))
    return C


def reduce_character(values):
    """Values on one period and a symbolic proof of the period, by reduction only.

    With F = C*F, the period D follows from  C*g*(v+D) -> g*v  for symbols g, v.
    """
    D, C = len(values), chain_program(values)
    w = closed(lam(0, ap(C, ap(0, 0))))
    F = Node(w, w)
    names = {v: k for k, v in CODES.items()}
    run = Run()
    got = [names[code(run.head(Node(F, num(n))))] for n in range(D)]
    # Values past one period, computed without using the period.
    again = [names[code(run.head(Node(F, num(n))))] for n in range(D, 3*D)]

    def shifts_by(k):
        g, v = Node(None, None), Node(None, None)       # inert symbols
        arg = v
        for _ in range(k):
            arg = Node(SUC, arg)
        r = Run()
        out = r.head(Node(Node(C, g), arg))
        return out.f is not None and r.head(out.f) is g and r.head(out.x) is v, r.steps

    proved, steps = shifts_by(D)
    return dict(values=got, repeats=again == got*2, period_proved=proved, period_steps=steps,
                other_shifts_accepted=[k for k in range(2*D+1) if k != D and shifts_by(k)[0]])


# ------------------------------------------------------ Dirichlet characters

def factor(n):
    p, out = 2, []
    while n > 1:
        q = 1
        while n % p == 0:
            n //= p
            q *= p
        if q > 1:
            out.append((p, q))
        p += 1
    return out


def characters(N):
    """All characters mod N as dicts unit -> exponent in Q/Z."""
    parts = []
    for p, q in factor(N):
        if p == 2:
            gens = [] if q == 2 else [(3, 2)] if q == 4 else [(q-1, 2), (5, q//4)]
        else:
            phi = q // p * (p-1)
            g = next(g for g in range(2, q) if gcd(g, q) == 1 and all(pow(g, phi//r, q) != 1 for r, _ in factor(phi)))
            gens = [(g, phi)]
        logs = {1 % q: ()}
        for g, order in gens:
            logs = {a * pow(g, e, q) % q: l + (e,) for a, l in logs.items() for e in range(order)}
        parts.append((q, [o for _, o in gens], logs))
    units = [a for a in range(1, N+1) if gcd(a, N) == 1]
    chars = [{a: Fraction(0) for a in units}]
    for q, orders, logs in parts:
        for i, o in enumerate(orders):
            chars = [{a: (c[a] + Fraction(e * logs[a % q][i], o)) % 1 for a in units} for c in chars for e in range(o)]
    return chars


def conductor(chi, N):
    return min(M for M in range(1, N+1) if N % M == 0 and all(e == 0 for a, e in chi.items() if a % M == 1 % M))


def decompose(values):
    """Write a periodic function as sum c * chi(n/d). Then L = sum c d^-s L(chi)."""
    D, out = len(values), []
    for d in range(1, D+1):
        if D % d:
            continue
        N = D // d
        for chi in characters(N):
            c = sum(float(values[d*a - 1]) * cmath.exp(-2j*cmath.pi*float(e)) for a, e in chi.items()) / len(chi)
            if abs(c) > 1e-10:
                real = all(2*e % 1 == 0 for e in chi.values())
                q = conductor(chi, N)
                sign = 1 if chi[N-1 if N > 1 else 1] == 0 else -1
                name = f"chi_{sign*q}" if real and q > 1 else "1" if q == 1 else f"complex mod {q}"
                out.append(dict(d=d, modulus=N, conductor=q, name=name,
                                c=str(Fraction(c.real).limit_denominator(10**6)) if abs(c.imag) < 1e-10 else str(c)))
    return out


def is_character(values):
    """On the least period: completely multiplicative and f(1) = 1."""
    D = len(values)
    return values[0] == 1 and all(values[(a*b-1) % D] == values[a-1]*values[b-1]
                                  for a in range(1, D+1) for b in range(1, D+1))


def completed(L, q, odd):
    """(q/pi)^(s/2) Gamma((s+a)/2) L(s): invariant under s -> 1-s for real primitive chi."""
    return lambda s: (q/math.pi)**(s/2) * gamma((s+odd)/2) * L(s)


def first_zero(Lam, step=0.1):
    t, old = step, Lam(0.5 + 1j*step).real
    while True:
        new = Lam(0.5 + 1j*(t+step)).real
        if old * new < 0:
            a, b = t, t + step
            for _ in range(45):
                m = (a+b)/2
                a, b = (m, b) if Lam(0.5+1j*m).real * old > 0 else (a, m)
            return a
        t, old = t + step, new
