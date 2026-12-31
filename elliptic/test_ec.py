"""Fast, independent checks. Run with python3 -B -m unittest discover -s elliptic."""

import unittest

from ec import LFunction, eta_product, primes
from experiment import CURVES, LMFDB, RANK, compare, sturm


class CurveTests(unittest.TestCase):
    def test_local_counts(self):
        for E in CURVES:
            for p in primes(41):
                affine = sum(on_curve_mod(E, x, y, p) for x in range(p) for y in range(p))
                self.assertEqual(E.ap(p), p - affine, (E.label, p))

    def test_coefficients(self):
        E = CURVES[0]
        a = E.coefficients(150)
        self.assertEqual(a[4], a[2]**2 - 2)
        self.assertEqual(a[121], a[11]**2)
        self.assertEqual(a[12], a[3] * a[4])
        self.assertEqual(a, eta_product(150, 11))

    def test_common_level(self):
        self.assertEqual([sturm(N) for N in (11, 14, 37, 389, 5077)], [2, 4, 6, 65, 846])
        for i, j, level, bound, first in [(0, 1, 11, 2, None), (0, 2, 11, 2, None),
                                          (4, 5, 37, 6, 2), (0, 3, 154, 48, 2)]:
            c = compare(CURVES[i], CURVES[j])
            self.assertEqual((c["level"], c["bound"], c["first_difference"]), (level, bound, first))
            self.assertEqual(len(c["left_coefficients"]), bound)

    def test_central_values(self):
        for E in CURVES:
            L = LFunction(E)
            w, errors = L.root_number()
            r, lead, _ = L.lead(w)
            self.assertLess(errors[w], 1e-11)
            self.assertGreater(errors[-w], 1e-3)
            self.assertEqual(r, RANK[E.label])
            self.assertAlmostEqual(lead, LMFDB[E.label], places=12)


def on_curve_mod(E, x, y, p):
    a1, a2, a3, a4, a6 = E.a
    return (y*y + a1*x*y + a3*y - x**3 - a2*x*x - a4*x - a6) % p == 0
