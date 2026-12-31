"""L-functions of small programs, with independent checks."""

import json
import math
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from pathlib import Path

from lfun import (completed, decompose, first_zero, from_source, from_values, hurwitz,
                  is_character, reduce_character)

HALF_UP = "(110*n+50)//100"
TIE = "(((110*n+50)//100)%2)*(1-(((110*n+50)%100+99)//100))"     # half-up minus half-even
SOURCES = {
    "1": "1", "n": "n", "n+1": "n+1", "n%2": "n%2", "n//2": "n//2", "n*(n+1)//2": "n*(n+1)//2",
    "chi_-4": "(n%2)*(2-n%4)", "round half up 1.1n": HALF_UP, "half up - half even": TIE,
    "min(n,3)": "min(n,3)",
}
SIGNS = {"chi_-3": [0, 1, -1], "chi_-4": [0, 1, 0, -1], "chi_5": [0, 1, -1, -1, 1],
         "chi_8": [0, 1, 0, -1, 0, -1, 0, 1], "chi_-7": [0, 1, 1, -1, 1, -1, -1]}
AT_ONE = {"chi_-3": math.pi/3/math.sqrt(3), "chi_-4": math.pi/4,
          "chi_5": 2*math.log((1+math.sqrt(5))/2)/math.sqrt(5),
          "chi_8": math.log(1+math.sqrt(2))/math.sqrt(2), "chi_-7": math.pi/math.sqrt(7)}


def program(item):
    name, src = item
    L = from_source(src)
    f = eval("lambda n: " + src)
    assert all(L.term(n) == f(n) for n in range(1, 5001))
    top = max(k for k, _ in L.coef)
    s, N = top + 4, 4000
    direct = sum(f(n) * n**-float(s) for n in range(1, N))
    # The tail is below max|f(n)|/n^top * N^(top+1-s)/(s-top-1).
    bound = 3 * sum(abs(float(L.coef.get((top, r), 0))) for r in range(1, L.D+1)) * N**(top+1-s)
    assert abs(L(s) - direct) < bound + 1e-9
    v = L.periodic()
    return name, dict(source=src, period=L.D, degree=top, values_used=L.tests,
                      poles={str(k+1): str(L.residue(k)) for k in range(top+1) if L.residue(k)},
                      at_0=str(L.at(0)), at_minus_1=str(L.at(1)),
                      least_period=v and len(v), is_character=bool(v) and is_character(v),
                      parts=decompose(v) if v else None)


def character(item):
    name, signs = item
    red = reduce_character(signs)
    assert red["values"] == signs and red["repeats"] and red["period_proved"]
    assert not red["other_shifts_accepted"]
    D = len(signs)
    got = red["values"]
    L = from_values(lambda xs: [got[x % D] for x in xs], D, 0)
    v = L.periodic()
    assert len(v) == D and is_character(v)
    odd = v[-2] == -1 if D > 2 else False
    Lam = completed(L, D, int(odd))
    err = max(abs(Lam(s) - Lam(1-s)) / abs(Lam(s)) for s in (0.3+2j, 0.8+5j, -1.5+1j, 2.2-3j))
    assert err < 1e-9 and abs(L(1) - AT_ONE[name]) < 1e-10
    return name, dict(reduction=red, L_at_1=L(1).real, at_0=str(L.at(0)), at_minus_1=str(L.at(1)),
                      functional_equation_error=err, first_zero=round(first_zero(Lam), 8))


def zero_counts(item):
    """Old Obs of a quadratic: is it zeta(s) L(s,chi) / zeta(2s)?"""
    name, poly, signs = item
    N, D = 1200, len(signs)
    f = eval("lambda x: " + poly)
    a = [0] + [sum(f(x) % n == 0 for x in range(n)) for n in range(1, N)]
    b = [0]*N
    for d in range(1, N):               # 1 * chi
        for m in range(d, N, d):
            b[m] += signs[d % D]
    mu = [0, 1] + [0]*(N-2)
    for n in range(1, N):
        for m in range(2*n, N, n):
            mu[m] -= mu[n]
    c = [0]*N
    for k in range(1, int(N**.5)+1):    # times 1/zeta(2s)
        for m in range(k*k, N, k*k):
            c[m] += mu[k] * b[m // (k*k)]
    return poly, dict(character=name, coefficients=N-1, mismatches=sum(x != y for x, y in zip(a, c)))


def tie_formula(_):
    """5^-s ((1-2^-s) zeta(s) - L(s,chi_-4)) / 2, and the real round()."""
    T, X, Z = from_source(TIE), from_source(SOURCES["chi_-4"]), from_source("1")
    worst = max(abs(T(s) - 5**-s * ((1-2**-s)*Z(s) - X(s))/2) for s in (2+0j, 0.5+3j, -1.3+1j, 3-2j))
    real = sum(((110*n+50)//100 - round(n*110/100)) != T.term(n) for n in range(1, 100_001))
    return "tie", dict(max_error=worst, mismatches_with_python_round=real)


def main():
    with ProcessPoolExecutor(4) as pool:
        a = pool.map(program, SOURCES.items())
        b = pool.map(character, SIGNS.items())
        c = pool.map(zero_counts, [("chi_-4", "x*x+1", SIGNS["chi_-4"]), ("chi_-3", "x*x+x+1", SIGNS["chi_-3"]),
                                   ("chi_5", "x*x-x-1", SIGNS["chi_5"]), ("chi_8", "x*x-2", SIGNS["chi_8"])])
        d = pool.map(tie_formula, [0])
        out = dict(programs=dict(a), characters=dict(b), old_obs=dict(c), rounding=dict(d))
    assert abs(hurwitz(2+0j, 1) - math.pi**2/6) < 1e-12
    out["zeta_first_zero"] = round(first_zero(completed(from_source("1"), 1, 0)), 8)
    Path(__file__).with_name("results.json").write_text(json.dumps(out, ensure_ascii=False, indent=1) + "\n")
    print(json.dumps(out, ensure_ascii=False))


if __name__ == "__main__":
    main()
