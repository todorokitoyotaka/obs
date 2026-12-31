"""Compare the one-operation calculus with the three-fraction machine."""

import json
import random
import sys
import threading
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent)]

from basis import HALT, Dec, Inc, compile_counters  # noqa: E402
from unit import (IDENTITY, ONE, Budget, code, execute, program,  # noqa: E402
                  size, step, tree, ZERO, SUC, fn, ap)

NAMED = {
    "a+b": [("dec", 0, 1, 2), ("inc", 1, 0, 0)],
    "b//2": [("dec", 1, 1, 3), ("dec", 1, 2, 3), ("inc", 0, 0, 0)],
    "2a": [("dec", 0, 1, 3), ("inc", 1, 2, 0), ("inc", 1, 0, 0)],
}


def fractions(prog):
    to = lambda n: n if n < len(prog) else HALT
    return compile_counters([Inc(r, to(a)) if k == "inc" else Dec(r, to(a), to(b)) for k, r, a, b in prog])


def exponents(x):
    out = []
    for p in (2, 3):
        e = 0
        while x % p == 0:
            x //= p
            e += 1
        out.append(e)
    assert x == 1
    return tuple(out)


def deep(job):
    """Run one job in a thread with a large stack, for deep trees."""
    sys.setrecursionlimit(10**6)
    threading.stack_size(512 * 2**20)
    box = []

    def body():
        try:
            box.append((True, job[0](*job[1:])))
        except BaseException as e:
            box.append((False, repr(e)))
    t = threading.Thread(target=body)
    t.start()
    t.join()
    if not box[0][0]:
        raise RuntimeError(box[0][1])
    return box[0][1]


def numbering(N):
    """The coding is a bijection, and the arithmetic K test is the tree test."""
    count = 0
    for n in range(N):
        t = tree(n)
        assert code(t) == n
        if n:
            k = t.f is not ZERO and t.f.f is not ZERO and t.f.f.f is ZERO and t.f.f.x is ZERO
            v = (n & -n).bit_length() - 1
            assert k == (v % 4 == 2)
            count += k
    return count


def named(name):
    prog = NAMED[name]
    G, M, rows = program(prog), fractions(prog), []
    for a in range(9):
        for b in range(9):
            c, d, steps = execute(program(prog), a, b)
            pc, x, ticks = M.run(2**a * 3**b, 10_000)
            assert pc is HALT and exponents(x) == (c, d)
            rows.append((ticks, steps))
    return dict(leaves=size(G), inputs=len(rows), fraction_steps=max(r[0] for r in rows),
                unit_steps=max(r[1] for r in rows))


def fuzz(seed, count=375):
    """Random programs, including ones that never halt."""
    r = random.Random(seed)
    halted = running = wrong = 0
    for _ in range(count):
        L = r.randint(1, 6)
        prog = [(r.choice(["inc", "dec", "dec"]), r.randrange(2), r.randint(0, L), r.randint(0, L)) for _ in range(L)]
        a, b = r.randint(0, 6), r.randint(0, 6)
        M = fractions(prog)
        pc, x, _ = M.run(2**a * 3**b, 400)
        if pc is HALT:
            halted += 1
            wrong += execute(program(prog), a, b)[:2] != exponents(x)
        else:
            running += 1
            try:
                execute(program(prog), a, b, 3_000)
                wrong += M.run(2**a * 3**b, 20_000)[0] is not HALT
            except Budget:
                pass
    return halted, running, wrong


def main():
    N = 200_000
    traces = {}
    for n in (4, 64, 2**24):
        seq = [n]
        while step(seq[-1]) != seq[-1]:
            seq.append(step(seq[-1]))
        traces[str(n)] = seq
    jobs = [(numbering, N), *((named, k) for k in NAMED), *((fuzz, s) for s in range(4))]
    with ProcessPoolExecutor(4) as pool:
        k_count, *rest = pool.map(deep, jobs)
    table = dict(zip(NAMED, rest))
    halted, open_, wrong = map(sum, zip(*rest[len(NAMED):]))

    S = fn(3, ap(0, 2, ap(1, 2)))
    result = dict(
        bijection_checked_below=N,
        k_redex=dict(count=k_count, below=N, density_limit=str(Fraction(2, 15))),
        traces=traces,
        numbers=dict(K=code(ONE), I=code(IDENTITY)),
        leaves=dict(K=size(ONE), I=size(IDENTITY), S=size(S), successor=size(SUC)),
        programs=table,
        random=dict(halted=halted, still_running=open_, mismatches=wrong))
    (HERE / "results.json").write_text(json.dumps(result, ensure_ascii=False, indent=1) + "\n")
    print(json.dumps(result, ensure_ascii=False, indent=1))
    assert wrong == 0


if __name__ == "__main__":
    main()
