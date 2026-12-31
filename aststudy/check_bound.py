"""Exact checks of the residue and special-value criterion in AST.md."""

import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "lfun"))
from lfun import Series, from_values


def check(D, d):
    # One column for every n^k on one class modulo D; each row is a
    # linear functional (residue or value at a nonpositive integer).
    basis = [Series(D, {(k, r): Fraction(1)}, {}, 0)
             for k in range(d+1) for r in range(1, D+1)]
    matrix = [[f.residue(k) for f in basis] for k in range(d+1)]
    matrix.extend([f.at(m) for f in basis] for m in range((D-1)*(d+1)))
    assert len(matrix) == len(basis)
    for j in range(len(basis)):
        pivot = next(i for i in range(j, len(matrix)) if matrix[i][j])
        matrix[j], matrix[pivot] = matrix[pivot], matrix[j]
        for row in matrix[j+1:]:
            factor = row[j] / matrix[j][j]
            row[j:] = [x - factor*y for x, y in zip(row[j:], matrix[j][j:])]


if __name__ == "__main__":
    for period in range(1, 7):
        for degree in range(3):
            check(period, degree)
    # P(x)=x(1-x)^3. The last required special value distinguishes it from zero.
    f = from_values(lambda xs: [[1, -3, 3, -1][(n-1) % 4] for n in xs], 4, 0)
    assert [f.residue(0), f.at(0), f.at(1), f.at(2)] == [0, 0, 0, Fraction(1, 2)]
    print("18 full-rank matrices over Q. Period-4 witness first differs at L(-2).")
