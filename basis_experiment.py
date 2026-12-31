"""Reproduce finite enumeration and exact comparisons for BASIS.md."""

import json
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations
from pathlib import Path

from basis import D, HALT, T, U, Dec, Inc, Machine, Site, compile_counters, corrections
from fractran import Fractran, coefficient, to_correction


MOVE = Machine([Site(T, 0)])
ADD = compile_counters([Dec(0, 1, HALT), Inc(1, 0)])
HALF = compile_counters([Dec(0, 1, HALT), Dec(0, 2, HALT), Inc(1, 0)])
REVERSE_HALF = compile_counters([Dec(1, 1, HALT), Dec(1, 2, HALT), Inc(0, 0)])
DOUBLE_BACK = compile_counters([
    Dec(0, 1, 3), Inc(1, 2), Inc(1, 0), Dec(1, 4, HALT), Inc(0, 3),
])
PARTIAL = Machine([Site(D, 1), Site(U, 1)])
CYCLE = Machine([Site(U, 1), Site(T, 2), Site(D, 0)])


def flag(source, on_zero):
    """Erase the source and add one to the other register on the chosen branch."""
    return compile_counters([
        Dec(source, 1, 2 if on_zero else HALT),
        Dec(source, 1, HALT if on_zero else 2),
        Inc(1-source, HALT),
    ])


def tail_interval(machine, t, q, k):
    """Enclose a terminal threshold probability using only halted Obs at t."""
    c = corrections(machine.observe(t)).get(HALT, {})
    missing = 1 - coefficient(c, 1)
    delta = coefficient(c, q**k) - coefficient(c, q**(k-1))
    estimate = delta / ((q-1) * q**(k-1))
    return max(Fraction(0), estimate - missing/(q-1)), min(Fraction(1), estimate + missing)


def read_bits(lo, hi, p, count):
    """Read only digits forced by the interval and the geometric input law."""
    bits = []
    for _ in range(count):
        lo, hi = p*lo, p*hi
        if hi < p-1:
            bits.append(0)
            hi = min(hi, 1)
        elif lo > 1:
            bits.append(1)
            lo = max(lo, p-1) - (p-1)
            hi -= p-1
        else:
            break
        if not 0 <= lo <= hi <= 1:
            raise ArithmeticError("Inconsistent interval")
    return bits


def recover():
    flags = []
    for source, p, q in [(0, 2, 3), (1, 3, 2)]:
        for on_zero in (True, False):
            machine = flag(source, on_zero)
            lo, hi = tail_interval(machine, 48, q, 1)
            exact = Fraction(p-1 if on_zero else 1, p)
            if not lo <= exact <= hi:
                raise ArithmeticError((p, on_zero))
            prefix = read_bits(lo, hi, p, 8)
            expected = [int((i == 0) == on_zero) for i in range(8)]
            if prefix != ([] if p == 2 else expected):
                raise ArithmeticError((p, on_zero, prefix))
            flags.append(dict(p=p, on_zero=on_zero, exact=str(exact),
                              interval=[str(lo), str(hi)], prefix=prefix))

    t, count = 24, 14
    values = [0] * count
    for k in range(1, 9):
        lo, hi = tail_interval(REVERSE_HALF, t, 2, k)
        bits = read_bits(lo, hi, 3, count)
        if len(bits) != count or (k == 8 and any(bits)):
            raise ArithmeticError((k, bits))
        values = [a+b for a, b in zip(values, bits)]
    if values != [b//2 for b in range(count)]:
        raise ArithmeticError(values)
    return dict(flags=flags, steps=t, threshold_count=8, recovered_half=values)


def alphabets():
    vertices = (1, 2, 3)
    edges = tuple(permutations(vertices, 2))
    counts = {}
    triples = []
    for k in range(len(edges) + 1):
        count = valid = 0
        for subset in combinations(edges, k):
            count += 1
            reach = set(subset)
            for mid in vertices:
                reach.update({(i, j) for i in vertices for j in vertices
                              if (i, mid) in reach and (mid, j) in reach})
            if all(edge in reach for edge in edges):
                valid += 1
                if k == 3:
                    triples.append([f"{a}/{b}" for b, a in subset])
        counts[k] = dict(total=count, strongly_connected=valid)
    return dict(counts=counts, minimal=triples)


def integer_examples():
    comparisons = 0
    for a in range(13):
        for b in range(13):
            for u in (1, 5, 7):
                x = u * 2**a * 3**b
                examples = (
                    (MOVE, u * 3**(a+b), a+1),
                    (ADD, u * 3**(a+b), 4*a+1),
                    (HALF, u * 3**(a//2+b), 6*(a//2)+2*(a%2)+1),
                    (REVERSE_HALF, u * 2**(a+b//2), 3*(b//2)+b%2+1),
                    (DOUBLE_BACK, u * 2**(2*a+b), 10*a+2*b+2),
                )
                for machine, output, cost in examples:
                    actual = machine.run(x, cost + 1)
                    if actual != (HALT, output, cost):
                        raise ArithmeticError((x, output, cost, actual))
                    comparisons += 1
    return comparisons


def joint_comparison(machine):
    """Enumerate a whole input period separately for each time and modulus."""
    states = comparisons = 0
    for t in range(5):
        width = 6**t
        forward = corrections(machine.observe(t))
        for n in range(1, 13):
            counts = Counter()
            for x in range(1, n * width + 1):
                pc, y, _ = machine.run(x, t)
                if y % n == 0:
                    counts[pc] += 1
            states += n * width
            for pc in [*range(len(machine.sites)), HALT]:
                direct = Fraction(counts[pc], width)
                pushed = coefficient(forward.get(pc, {}), n)
                queries = {(pc, n): Fraction(1)}
                for _ in range(t):
                    queries = machine.pull(queries)
                # Initially all A[0,n] are 1, all other labels are empty.
                pulled = sum(w for (label, _), w in queries.items() if label == 0)
                if not direct == pushed == pulled:
                    raise ArithmeticError((t, n, pc, direct, pushed, pulled))
                comparisons += 1
    return dict(inputs=states, joint_coefficients=comparisons)


def transfer_comparison():
    ordinary = Fractran([T])
    rows = []
    for k in (0, 1, 2, 4, 8, 16, 32, 64):
        weights = MOVE.observe(k)
        merged = defaultdict(Fraction)
        for (_, d), value in weights.items():
            merged[d] += value
        terms = to_correction(merged)
        halt = sum((w for (pc, _), w in weights.items() if pc is HALT), Fraction())
        if (weights != ADD.observe(4*k) or halt != 1 - Fraction(1, 2**k)
                or terms != ordinary.correction(ordinary.distribution(k))):
            raise ArithmeticError(k)
        rows.append(dict(k=k, halted=str(halt), correction_terms=len(terms)))
    return rows


def halt_examples():
    rows = []
    for t in (3, 6, 12, 24, 48, 96):
        if CYCLE.observe(t) != {(0, 1): Fraction(1)}:
            raise ArithmeticError(t)
        row = {"t": t}
        for name, machine in (("half", HALF), ("double_back", DOUBLE_BACK),
                              ("partial", PARTIAL), ("cycle", CYCLE)):
            dist = machine.observe(t)
            mass = sum((w for (pc, _), w in dist.items() if pc is HALT), Fraction())
            row[name] = str(mass)
        rows.append(row)
    return rows


if __name__ == "__main__":
    machines = dict(move=MOVE, add=ADD, half=HALF, reverse_half=REVERSE_HALF,
                    double_back=DOUBLE_BACK,
                    partial=PARTIAL, cycle=CYCLE)
    result = dict(alphabets=alphabets(), integer_comparisons=integer_examples(),
                  periods={name: joint_comparison(m) for name, m in machines.items()},
                  transfer=transfer_comparison(), halt_density=halt_examples(),
                  reconstruction=recover())
    output = json.dumps(result, indent=2)
    Path(__file__).with_name("basis_results.json").write_text(output + "\n", encoding="utf-8")
    print(output)
