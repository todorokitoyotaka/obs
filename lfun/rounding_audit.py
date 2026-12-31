"""Compare integer programs on n >= 1 by the poles of their squared difference."""

import json
from fractions import Fraction
from pathlib import Path

from lfun import from_source


def audit(left, right):
    """Trusted expressions only. Square each difference before forming its series."""
    delta = f"(({left})-({right}))"
    signed = from_source(delta)
    square = from_source(f"{delta}*{delta}")
    top = max((k for k, _ in square.coef), default=None)
    # For a nonzero polynomial tail, the leading residue is a mean of
    # nonnegative squares and cannot cancel across residue classes.
    if top is not None:
        assert top % 2 == 0 and square.residue(top) > 0
    exceptions = sorted(n for n, c in square.finite.items() if c)
    return dict(equal=top is None and not exceptions,
                squared_pole=None if top is None else top + 1,
                leading_residue=str(square.residue(top)) if top is not None else "0",
                corrections=exceptions,
                mean_delta=str(signed.residue(0)) if not top else None,
                mean_square=str(square.residue(0)) if not top else None,
                period=signed.periodic())


def half_even(numerator):
    """Round numerator/10 to nearest, choosing even on a tie."""
    up = f"(({numerator}+5)//10)"
    tie = f"(1-(({numerator}+5)%10+9)//10)"
    return f"({up}-({up}%2)*{tie})"


def examples():
    total = half_even("11*n")
    tax = f"n+{half_even('n')}"
    pairs = {
        "up_total": ("(11*n+5)//10", total),
        "total_tax": (total, tax),
        "up_tax": ("(11*n+5)//10", "n+(n+5)//10"),
        "finite": ("min(n,3)", "3"),
        "slope": ("n", "2*n"),
    }
    out = {name: audit(*pair) for name, pair in pairs.items()}
    assert out["up_tax"]["equal"]
    assert out["finite"]["corrections"] == [1, 2] and not out["finite"]["equal"]
    assert out["slope"]["squared_pole"] == 3
    for name in ("up_total", "total_tax", "up_tax"):
        row = out[name]
        values = row["period"]
        assert values and all(v in (-1, 0, 1) for v in values)
        row["period"] = list(map(int, values))
        row["mismatch_rate"] = row["mean_square"]  # delta^2 is the indicator here
        for n in range(1, 10001):
            up = (11*n+5)//10
            total_even = round(Fraction(11*n, 10))
            tax_even = n + round(Fraction(n, 10))
            reference = {"up_total": up-total_even, "total_tax": total_even-tax_even,
                         "up_tax": up-(n+(n+5)//10)}
            assert values[(n-1) % len(values)] == reference[name]
    # Both sequences have period 20. Test a whole period against chi_-4(n/5).
    chi = [0, 1, 0, -1]
    assert out["total_tax"]["period"] == [
        chi[(n//5) % 4] if n % 5 == 0 else 0 for n in range(1, 21)]
    assert out["total_tax"]["mean_delta"] == "0"
    assert out["total_tax"]["mismatch_rate"] == "1/10"
    return out


if __name__ == "__main__":
    data = json.dumps(examples(), ensure_ascii=False, indent=2) + "\n"
    Path(__file__).with_name("rounding.json").write_text(data)
    print(data)
