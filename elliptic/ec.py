"""L-functions of elliptic curves over Q, from point counts mod p.

  Lambda(s) = (sqrt N / 2 pi)^s Gamma(s) L(E, s)
            = sum a_n int_1^inf (u^(s-1) + w u^(1-s)) exp(-2 pi n u / sqrt N) du.

The integral is done by double-exponential quadrature. Nothing is imported
beyond the standard library.
"""

import cmath
import math
from dataclasses import dataclass
from functools import cached_property


def primes(n):
    s = bytearray([1]) * (n + 1)
    s[:2] = b"\0\0"
    for i in range(2, int(n**.5) + 1):
        if s[i]:
            s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n + 1) if s[i]]


@dataclass(frozen=True)
class Curve:
    label: str
    a: tuple            # a1 a2 a3 a4 a6, a minimal model
    N: int

    @cached_property
    def b(self):
        a1, a2, a3, a4, a6 = self.a
        return a1*a1 + 4*a2, 2*a4 + a1*a3, a3*a3 + 4*a6

    @cached_property
    def disc(self):
        a1, a2, a3, a4, a6 = self.a
        b2, b4, b6 = self.b
        b8 = a1*a1*a6 + 4*a2*a6 - a1*a3*a4 + a2*a3*a3 - a4*a4
        return -b2*b2*b8 - 8*b4**3 - 27*b6*b6 + 9*b2*b4*b6

    def ap(self, p):
        """p + 1 - #E(F_p), counting the point at infinity."""
        a1, a2, a3, a4, a6 = self.a
        count = 0
        if p == 2:
            for x in range(2):
                for y in range(2):
                    count += (y*y + a1*x*y + a3*y - x**3 - a2*x*x - a4*x - a6) % 2 == 0
            return p - count
        sq = [0] * p
        for y in range(p):
            sq[y*y % p] += 1
        for x in range(p):
            r = x**3 + a2*x*x + a4*x + a6
            d = ((a1*x + a3)**2 + 4*r) % p          # (2y + a1 x + a3)^2 = d
            count += sq[d]
        return p - count

    def coefficients(self, n):
        a = [0, 1] + [0] * (n - 1)
        done = [False] * (n + 1)
        done[1] = True
        for p in primes(n):
            ap, bad = self.ap(p), self.N % p == 0
            pk, prev, cur = p, 1, ap
            while pk <= n:                             # a_{p^k}
                a[pk] = cur
                done[pk] = True
                prev, cur = cur, ap*cur - (0 if bad else p)*prev
                pk *= p
        for m in range(2, n + 1):                      # multiplicative
            if not done[m]:
                p = next(q for q in range(2, m + 1) if m % q == 0)
                pk = p
                while m % (pk*p) == 0:
                    pk *= p
                a[m] = a[pk] * a[m // pk]
        return a


# ---------------------------------------------------------------- quadrature

H = 1 / 24
NODES = [(math.exp(math.pi/2*math.sinh(k*H)), math.pi/2*math.cosh(k*H)*math.exp(math.pi/2*math.sinh(k*H))*H)
         for k in range(-150, 151)]


def integral(x, g, start=1.0):
    """int_start^inf g(log u) e^(-x u) du, with u = start + t/x."""
    return math.exp(-x*start) / x * sum(w * g(math.log(start + t / x)) * math.exp(-t) for t, w in NODES if t < 60)


class LFunction:
    def __init__(self, curve, terms=None):
        self.E = curve
        self.A = math.sqrt(curve.N) / (2 * math.pi)
        self.n = terms or int(45 * self.A) + 20
        self.a = curve.coefficients(self.n)

    def lam(self, s, w, split=1.0):
        """Any split point gives the same value, but only for the true sign w."""
        return sum(c * (integral(n / self.A, lambda L: cmath.exp((s-1)*L), split)
                        + w * integral(n / self.A, lambda L: cmath.exp((1-s)*L), 1/split))
                   for n, c in enumerate(self.a) if c)

    def root_number(self):
        """The sign of the functional equation, from the split test."""
        s = 1.13 + 0.71j
        err = {w: abs(self.lam(s, w, 1.0) - self.lam(s, w, 1.37)) for w in (1, -1)}
        return min(err, key=err.get), err

    def derivatives(self, w, top=4):
        """Lambda^(k)(1) for k = 0..top. Odd or even ones vanish by the sign."""
        return [sum(c * integral(n / self.A, lambda L: L**k) for n, c in enumerate(self.a) if c) * (1 + w*(-1)**k)
                for k in range(top + 1)]

    def lead(self, w, tol=1e-6):
        """Analytic rank r and L^(r)(1)/r!."""
        d = self.derivatives(w)
        r = next(k for k, v in enumerate(d) if abs(v) > tol)
        return r, d[r] / (self.A * math.factorial(r)), d

    def critical(self, t, w):
        v = self.lam(1 + 1j*t, w)
        return (v if w == 1 else v / 1j).real          # real on the line

    def zeros(self, w, top=12.0, step=0.05):
        out, t, old = [], step, self.critical(step, w)
        while t < top:
            new = self.critical(t + step, w)
            if old * new < 0:
                a, b = t, t + step
                for _ in range(40):
                    m = (a + b) / 2
                    a, b = (m, b) if self.critical(m, w) * old > 0 else (a, m)
                out.append(a)
            t, old = t + step, new
        return out


def period(E):
    """Omega: real period times the number of real components."""
    b2, b4, b6 = E.b
    roots = cubic_roots(4, b2, 2*b4, b6)
    real = sorted(r.real for r in roots if abs(r.imag) < 1e-9)
    e1 = real[-1]
    others = [r for r in roots if abs(r - e1) > 1e-9]
    q = lambda x: ((x - others[0]) * (x - others[1])).real
    # omega = 2 int_0^inf dt / sqrt(q(e1 + t^2)); t = tan(theta)
    m = 4000
    s = 0.0
    for i in range(m):
        th = (i + .5) * (math.pi/2) / m
        t = math.tan(th)
        s += 1 / math.sqrt(q(e1 + t*t)) / math.cos(th)**2
    omega = 2 * s * (math.pi/2) / m
    return omega * (2 if E.disc > 0 else 1)


def agm_period(E):
    """The same quantity by the AGM, for a check."""
    b2, b4, b6 = E.b
    r = sorted(cubic_roots(4, b2, 2*b4, b6), key=lambda z: (abs(z.imag) > 1e-9, -z.real))
    e1 = r[0].real
    if E.disc > 0:
        e2, e3 = r[1].real, r[2].real
        a, b = math.sqrt(e1 - e3), math.sqrt(e1 - e2)
        mult = 2
    else:
        z = r[1]
        a, b = 2*abs(cmath.sqrt(e1 - z)), math.sqrt(2*abs(e1 - z) + 2*(e1 - z.real))
        mult = 1
    for _ in range(60):
        a, b = (a + b)/2, math.sqrt(a*b)
    return mult * 2 * math.pi / (2 * a) if E.disc > 0 else 2 * math.pi / a * mult


def cubic_roots(a, b, c, d):
    """Durand-Kerner for a cubic."""
    b, c, d = b/a, c/a, d/a
    z = [complex(.4, .9)**k for k in range(3)]
    for _ in range(500):
        z = [zi - (zi**3 + b*zi*zi + c*zi + d) / math.prod(zi - zj for j, zj in enumerate(z) if j != i)
             for i, zi in enumerate(z)]
    return z


def eta_product(n, level):
    """q prod (1-q^k)^2 (1-q^{11k})^2 for level 11, coefficients 1..n."""
    c = [0]*(n+1)
    c[1] = 1
    for k in range(1, n+1):
        for step in (k, level*k):
            if step > n:
                continue
            for _ in range(2):
                for m in range(n, step, -1):
                    c[m] -= c[m - step]
    return c
