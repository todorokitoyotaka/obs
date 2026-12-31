"""Elliptic-curve L-functions: ranks, special values, modularity and Sturm bounds."""

import json
import math
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from functools import reduce
from pathlib import Path

from ec import Curve, LFunction, agm_period, eta_product, period, primes

CURVES = [
    Curve("11a1", (0, -1, 1, -10, -20), 11),
    Curve("11a2", (0, -1, 1, -7820, -263580), 11),
    Curve("11a3", (0, -1, 1, 0, 0), 11),
    Curve("14a1", (1, 0, 1, 4, -6), 14),
    Curve("37a1", (0, 0, 1, -1, 0), 37),
    Curve("37b1", (0, 1, 1, -23, -50), 37),
    Curve("389a1", (0, 1, 1, -2, 0), 389),
    Curve("5077a1", (0, 0, 1, -7, 6), 5077),
]
# LMFDB: special values and the rank-1 regulator, to compare with, not to compute from.
# Keys use Cremona labels. See ELLIPTIC.md for the LMFDB label correspondence.
LMFDB = {"11a1": 0.253841860855911, "11a2": 0.253841860855911, "11a3": 0.253841860855911,
         "14a1": 0.330223659344481, "37a1": 0.305999773834052, "37b1": 0.725681061936153,
         "389a1": 0.759316500288427, "5077a1": 1.73184990011930}
RANK = {"11a1": 0, "11a2": 0, "11a3": 0, "14a1": 0, "37a1": 1, "37b1": 0, "389a1": 2, "5077a1": 3}
REGULATOR_37A = 0.0511114082399688
POINTS = {"37a1": [(0, 0)], "389a1": [(0, 0), (1, 0)], "5077a1": [(1, 0), (2, 0), (0, 2)]}


def sturm(N):
    m = N
    for p in primes(N):
        if N % p == 0:
            m = m * (p + 1) // p
    return m // 6          # weight 2 on Gamma_0(N): floor(k m / 12)


def on_curve(E, x, y):
    a1, a2, a3, a4, a6 = E.a
    return y*y + a1*x*y + a3*y == x**3 + a2*x*x + a4*x + a6


def analyse(E):
    L = LFunction(E)
    w, err = L.root_number()
    r, lead, d = L.lead(w)
    om, om2 = period(E), agm_period(E)
    good = [p for p in primes(200) if E.N % p and p > 2]
    torsion_bound = reduce(math.gcd, (p + 1 - E.ap(p) for p in good))
    t = [round(x/10, 1) for x in range(0, 121)]
    out = dict(label=E.label, N=E.N, a=E.a, disc=E.disc, terms=L.n, root_number=w,
               split_error={str(k): v for k, v in err.items()}, rank=r, leading=lead,
               derivatives=d, omega=om, omega_agm=om2, torsion_bound=torsion_bound,
               zeros=L.zeros(w, 12.0), sturm=sturm(E.N), ap=[E.ap(p) for p in primes(100)],
               Z=[L.critical(x, w) for x in t], t=t)
    if r == 0:
        out["L_over_omega"] = str(Fraction(lead / om).limit_denominator(1000))
        out["L_over_omega_error"] = abs(lead/om - float(Fraction(out["L_over_omega"])))
    out["lmfdb_error"] = abs(lead - LMFDB[E.label])
    assert r == RANK[E.label] and out["lmfdb_error"] < 1e-12, E.label
    assert err[w] < 1e-11 and err[-w] > 1e-3, E.label
    assert abs(om - om2) < 1e-9, E.label
    if E.label in POINTS:
        out["points"] = [p for p in POINTS[E.label] if on_curve(E, *p)]
    return out


def sato_tate(item):
    """a_p / 2 sqrt p for one block of primes."""
    E, lo, hi = item
    return [E.ap(p) / (2*math.sqrt(p)) for p in primes(hi) if p >= lo and E.N % p]


def same_ap(item):
    E, F, top = item
    return [p for p in primes(top) if E.ap(p) != F.ap(p)][:3]


def compare(E, F):
    """Compare full q-expansions through the Sturm bound at a common level."""
    level = math.lcm(E.N, F.N)
    bound = sturm(level)
    left, right = E.coefficients(bound), F.coefficients(bound)
    first = next((i for i in range(1, bound + 1) if left[i] != right[i]), None)
    return dict(left=E.label, right=F.label, level=level, bound=bound, first_difference=first,
                left_coefficients=left[1:], right_coefficients=right[1:])


def main():
    by = {E.label: E for E in CURVES}
    top = 10_000
    blocks = [(by["11a1"], lo, lo + 8000) for lo in range(0, 32_000, 8000)]
    pairs = [("11a1", "11a2"), ("11a1", "11a3"), ("37a1", "37b1"), ("11a1", "14a1")]
    with ProcessPoolExecutor(4) as pool:
        curves = list(pool.map(analyse, CURVES))
        st = [x for b in pool.map(sato_tate, blocks) for x in b]
        diff = list(pool.map(same_ap, [(by[a], by[b], top) for a, b in pairs]))

    a = by["11a1"].coefficients(3000)
    eta = eta_product(3000, 11)
    modular = sum(x != y for x, y in zip(a[1:], eta[1:]))

    assert modular == 0
    checks = []
    for (left, right), different in zip(pairs, diff):
        check = compare(by[left], by[right])
        assert (check["first_difference"] is None) == (not different)
        checks.append(dict(check, differ_at=different, checked_to=top))

    bins = [0] * 20
    for x in st:
        bins[min(19, int((x + 1) * 10))] += 1
    semicircle = [len(st) * (2/math.pi) * (
        (lambda u: u*math.sqrt(1-u*u)/2 + math.asin(u)/2)((i+1)/10 - 1) -
        (lambda u: u*math.sqrt(1-u*u)/2 + math.asin(u)/2)(i/10 - 1)) for i in range(20)]
    moments = {k: sum((2*x)**k for x in st) / len(st) for k in (2, 4, 6)}     # Catalan 1, 2, 5

    out = dict(
        curves=curves,
        sturm_checks=checks,
        modularity=dict(curve="11a1", form="q prod (1-q^n)^2 (1-q^11n)^2", coefficients=3000, mismatches=modular),
        regulator_37a=dict(lmfdb_regulator=REGULATOR_37A, ratio=curves[4]["leading"] / (curves[4]["omega"] * REGULATOR_37A)),
        sato_tate=dict(curve="11a1", primes=len(st), bins=bins, semicircle=semicircle, moments=moments))
    Path(__file__).with_name("results.json").write_text(json.dumps(out, ensure_ascii=False, indent=1) + "\n")
    for c in curves:
        print(c["label"], c["root_number"], c["rank"], f'{c["leading"]:.12f}', c.get("lmfdb_error"), c.get("L_over_omega"),
              c["torsion_bound"], f'{c["omega"]:.10f}', abs(c["omega"]-c["omega_agm"]) < 1e-9, [round(z, 4) for z in c["zeros"][:3]])
    print([(c["level"], c["bound"], c["first_difference"]) for c in checks], out["modularity"], out["regulator_37a"], len(st), moments)


if __name__ == "__main__":
    main()
