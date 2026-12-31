"""Three total U/T/D machines that erase both exponents at different costs."""

from basis import D, HALT, T, U, Machine, Site


# Drain B, then erase A with T,D pairs.
LINEAR = Machine([Site(D, 0, 1), Site(T, 2), Site(D, 1)])

# Drain B. Move A into B, discard one, then move the rest back. Repeat.
QUADRATIC = Machine([
    Site(D, 0, 1), Site(T, 1, 2), Site(D, 3), Site(D, 4, 1), Site(U, 3),
])


def _scale(graph, label, p, q, yes, no):
    """Lower a guarded n -> pn/q on A, with B=0 on entry and exit."""
    # Move n tokens to B, tracking n modulo q in the control state.
    for i in range(q):
        here = label if i == 0 else (label, "scan", i)
        nxt = label if i+1 == q else (label, "scan", i+1)
        branch = (label, "take", 0) if i == 0 else (label, "undo")
        graph[here] = Site(T, nxt, branch)
    # On success, read q tokens for each p written. Only the first D of
    # a group can fail because the input was a multiple of q.
    for i in range(q):
        nxt = (label, "take", i+1) if i+1 < q else (label, "put", 0)
        graph[label, "take", i] = Site(D, nxt, yes)
    for i in range(p):
        nxt = (label, "put", i+1) if i+1 < p else (label, "take", 0)
        graph[label, "put", i] = Site(U, nxt)
    if q > 1:
        graph[label, "undo"] = Site(D, (label, "copy"), no)
        graph[label, "copy"] = Site(U, (label, "undo"))


def _exponential():
    graph = {
        "drain": Site(D, "drain", "positive"),
        "positive": Site(T, "restore"),
        "restore": Site(D, "unit"),
        "unit": Site(U, "seed"),
        "erase": Site(T, "drop"),
        "drop": Site(D, "erase"),
    }
    _scale(graph, "seed", 5, 1, "halve", HALT)
    _scale(graph, "halve", 1, 2, "grow", "erase")
    # Continue converting factors of 5 until none are left.
    _scale(graph, "grow", 9, 5, "grow", "convert")
    _scale(graph, "convert", 5, 3, "convert", "halve")
    index = {key: i for i, key in enumerate(graph)}
    index[HALT] = HALT
    return Machine(Site(s.ratio, index[s.yes], index[s.no]) for s in graph.values())


EXPONENTIAL = _exponential()


def exponential_cost(a, b=0):
    """Count primitive steps and final A before erasure, without constructing 2**A."""
    if min(a, b) < 0:
        raise ValueError("Negative counter")
    if not a:
        return b+2, 0
    cost = b+1 + 3  # drain B and check/restore A
    n = a
    pc = "seed"
    macros = {
        "seed": (5, 1, "halve", None),
        "halve": (1, 2, "grow", None),
        "grow": (9, 5, "grow", "convert"),
        "convert": (5, 3, "convert", "halve"),
    }
    while pc is not None:
        p, q, yes, no = macros[pc]
        if n % q:
            cost += 3*n + 2
            pc = no
        else:
            out = p * (n//q)
            cost += 2*n + out + 2
            n = out
            pc = yes
    return cost + 2*n + 1, n


def quadratic_cost(a, b=0):
    if min(a, b) < 0:
        raise ValueError("Negative counter")
    return b + 3 + (3*a*a + 5*a)//2


def linear_cost(a, b=0):
    if min(a, b) < 0:
        raise ValueError("Negative counter")
    return b + 2 + 2*a
