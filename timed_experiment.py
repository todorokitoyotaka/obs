"""Exact first-halt experiments and a separate local wall-clock measurement."""

import json
import platform
from fractions import Fraction
from itertools import product
from math import gcd
from pathlib import Path
from statistics import median
from time import perf_counter_ns

from basis import HALT, Machine, Site
from basis_experiment import ADD, CYCLE, DOUBLE_BACK, HALF, MOVE, PARTIAL, REVERSE_HALF
from tagged_experiment import collision
from tagged_obs import observe
from timed_obs import observe_time, time_series


def chain(first, second):
    """Independent oracle: splice the actual control graphs at the halt edges."""
    offset = len(first.sites)

    def jump(dest):
        return offset if dest is HALT else dest

    def shift(dest):
        return HALT if dest is HALT else dest + offset

    return Machine([Site(s.ratio, jump(s.yes), jump(s.no)) for s in first.sites] +
                   [Site(s.ratio, shift(s.yes), shift(s.no)) for s in second.sites])


def check_inputs(machine, table):
    limit = table.outputs.t
    grid = [*range(limit+1), limit+1, limit+37]
    for a, b in product(grid, repeat=2):
        pc, y, cost = machine.run(35 * 2**a * 3**b, limit)
        result = table(a, b)
        if result is None:
            if pc is HALT:
                raise ArithmeticError((a, b, y, cost))
        else:
            (c, d), steps = result
            if pc is not HALT or cost != steps or y != 35 * 2**c * 3**d:
                raise ArithmeticError((a, b, result, pc, y, cost))
    return len(grid)**2


def composition():
    machines = [MOVE, ADD, HALF, REVERSE_HALF, DOUBLE_BACK, PARTIAL, CYCLE,
                collision(False), collision(True)]
    tables = []
    single = pairs = values = 0
    for machine in machines:
        for t in (0, 1, 4, 9):
            signature = observe_time(machine, t)
            table = signature.recover()
            if (signature.outputs != observe(machine, t) or table.encode() != signature
                    or sum(time_series(machine, t)) != signature.outputs[1]):
                raise ArithmeticError(("signature", t))
            single += check_inputs(machine, table)
        tables.append(table)

    for i, j in product(range(len(machines)), repeat=2):
        oracle = chain(machines[i], machines[j])
        combined = tables[i].then(tables[j])
        expected = observe_time(oracle, 9)
        if combined.encode() != expected:
            raise ArithmeticError(("composition", i, j))
        values += len(expected.outputs) + sum(map(len, expected.time_bits))
        pairs += check_inputs(oracle, combined)
    shared = tables[0].then(tables[0]).encode().outputs[1]
    separate = tables[0].outputs.then(tables[0].outputs)
    # For the fixed 4+5 comparison impose each deadline before composing.
    fixed = observe_time(MOVE, 4).recover().outputs.then(observe_time(MOVE, 5).recover().outputs)
    if shared != Fraction(255, 256) or fixed.encode()[1] != Fraction(15, 16):
        raise ArithmeticError("Deadline comparison")
    return dict(single_inputs=single, ordered_pairs=len(machines)**2, pair_inputs=pairs,
                signature_values=values, move_twice=dict(shared_9=shared,
                fixed_4_plus_5=fixed.encode()[1], independent_9_each=separate.encode()[1]))


def exact():
    limit = 25
    cases = {}
    comparisons = 0
    for name, program, stride in (("move", MOVE, 1), ("add", ADD, 4)):
        for m in (1, 2, 3, 5, 9, 15, 225, 5**18):
            observed = time_series(program, limit, m)
            reference = [Fraction()] * (limit+1)
            if m % 2:
                for a in range((limit-1)//stride+1):
                    reference[1+stride*a] = Fraction(gcd(m, 15**a), 2**(a+1))
            if observed != tuple(reference):
                raise ArithmeticError((name, m))
            comparisons += len(reference)
        dist = time_series(program, limit)
        cases[name] = dict(first_10_steps=dist[1:11], halted_by_9=sum(dist[:10]),
                           mean_steps=1+stride, p95_steps=1+4*stride)
    cases["comparisons"] = comparisons
    cases["partial_by_25"] = sum(time_series(PARTIAL, limit))
    cases["cycle_by_25"] = sum(time_series(CYCLE, limit))
    return cases


def wall_clock():
    """Interleave batches. Exclude input construction and symbolic observation."""
    repeats, batch = 11, 500
    cases = [(name, machine, (2**bits + 1) * 2**8)
             for bits in (2, 4096) for name, machine in (("move", MOVE), ("add", ADD))]
    samples = [[] for _ in cases]
    for _, machine, x in cases:
        for _ in range(100):
            machine.run(x, 33)
    for r in range(repeats):
        for offset in range(len(cases)):
            i = (r+offset) % len(cases)
            _, machine, x = cases[i]
            start = perf_counter_ns()
            for _ in range(batch):
                machine.run(x, 33)
            samples[i].append(perf_counter_ns() - start)
    rows = []
    for (name, machine, x), times in zip(cases, samples):
        pc, y, steps = machine.run(x, 33)
        if pc is not HALT or y != (x // 256) * 3**8:
            raise ArithmeticError(name)
        rows.append(dict(program=name, input_bits=x.bit_length(), steps=steps,
                         median_ns_per_run=round(median(times)/batch), batch_ns=times))
    return dict(python=platform.python_version(), system=platform.system(),
                arch=platform.machine(), batch=batch, repeats=repeats, rows=rows)


if __name__ == "__main__":
    report = dict(exact=exact(), composition=composition(), wall_clock=wall_clock())
    output = json.dumps(report, indent=2, default=str)
    Path(__file__).with_name("timed_results.json").write_text(output + "\n", encoding="utf-8")
    print(output)
