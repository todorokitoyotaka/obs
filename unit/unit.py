"""The calculus  f*x = 2^f (2x+1)  on natural numbers, run on shared trees.

Numbers in this calculus become towers of powers quickly, so execution uses the
unique tree of a number. `code` and `tree` convert when the number is small.
"""


class Node:
    __slots__ = ("f", "x", "to")

    def __init__(self, f, x):
        self.f, self.x, self.to = f, x, None


ZERO = Node(None, None)


def op(f, x):
    return (2*x + 1) << f


def tree(n):
    if n == 0:
        return ZERO
    v = (n & -n).bit_length() - 1
    return Node(tree(v), tree(n >> v+1))


def code(t):
    t = follow(t)
    return 0 if t is ZERO else op(code(t.f), code(t.x))


def step(n):
    """Leftmost-outermost step as one function on integers. Fixed points are normal."""
    if n == 0:
        return 0
    v = (n & -n).bit_length() - 1
    z = n >> v+1
    if v:
        u = (v & -v).bit_length() - 1
        y = v >> u+1
        if u == 1:                      # v = 2 mod 4
            return y
        if u % 4 == 3:                  # v_2(v) = 3 mod 4
            return op(op(y, z), op(u >> 2, z))
    w = step(v)
    return op(w, z) if w != v else op(v, step(z))


def follow(t):
    while t.to is not None:
        t = t.to
    return t


class Budget(Exception):
    pass


class Run:
    def __init__(self, limit=10**7):
        self.steps, self.limit = 0, limit

    def head(self, t):
        """Call-by-need reduction until the root can no longer be a redex."""
        t = follow(t)
        while t.f is not None:             # atoms: ZERO and inert variables
            f = self.head(t.f)
            t.f = f
            if f.f is None:
                break
            g = follow(f.f)
            if g.f is None or follow(g.f) is not ZERO:
                break
            u = g.x = self.head(g.x)
            if u is ZERO:
                new = f.x
            elif u.f is None:
                break
            elif follow(u.f) is ZERO:
                new = Node(Node(f.x, t.x), Node(u.x, t.x))
            else:
                break
            self.steps += 1
            if self.steps > self.limit:
                raise Budget
            new = follow(new)
            t.to = new
            t = new
        return t


# ---------------------------------------------- the constructions of Unit.lean

ONE = Node(ZERO, ZERO)
IDENTITY = tree(24)


def app(f, *xs):
    for x in xs:
        f = Node(f, x)
    return f


def lam(i, t):
    """Terms are nodes, integers (variables), or pairs (application)."""
    if isinstance(t, Node):
        return (ONE, t)
    if isinstance(t, int):
        return IDENTITY if t == i else (ONE, t)
    f, a = t
    return ((ZERO, (ZERO, lam(i, a))), lam(i, f))


def closed(t):
    return t if isinstance(t, Node) else Node(closed(t[0]), closed(t[1]))


def ap(f, *xs):
    for x in xs:
        f = (f, x)
    return f


def fn(k, t):
    for i in reversed(range(k)):
        t = lam(i, t)
    return closed(t)


SUC = fn(3, ap(2, 0))


def num(n):
    t = ONE
    for _ in range(n):
        t = Node(SUC, t)
    return t


def read(run, t):
    n = 0
    while run.head(app(t, ZERO, app(ONE, ONE))) is not ZERO:
        t = app(t, ZERO, IDENTITY)
        n += 1
    return n


def instruction(i):
    kind, reg, a, b = i
    if kind == "inc":
        args = [(SUC, 1), 2] if reg == 0 else [1, (SUC, 2)]
        return fn(3, ap(0, num(a), *args))
    here, other = (1, 2) if reg == 0 else (2, 1)
    pred = fn(3, ap(0, num(a), 2, 1) if reg == 0 else ap(0, num(a), 1, 2))
    return fn(3, ap(here, ap(0, num(b), 1, 2), ap(pred, 0, other)))


def program(code):
    """One closed tree G with  G*l*a*b  ->  (0*a')*b'  when line l halts."""
    D = fn(4, ap(ZERO, 2, 3))
    for i in reversed(code):
        rest = fn(4, ap(D, 0, 3, 1, 2))
        D = fn(4, ap(1, ap(instruction(i), 0, 2, 3), ap(rest, 0, 2, 3)))
    w = closed(lam(0, ap(D, ap(0, 0))))
    return Node(w, w)


def size(t):
    """Leaves of the unfolded tree, counted without unfolding shared parts."""
    memo = {id(ZERO): 1}

    def go(t):
        t = follow(t)
        if id(t) not in memo:
            memo[id(t)] = go(t.f) + go(t.x)
        return memo[id(t)]
    return go(t)


def execute(G, a, b, limit=10**6):
    run = Run(limit)
    out = run.head(app(G, num(0), num(a), num(b)))
    steps = run.steps
    pair = follow(out.f)
    assert follow(pair.f) is ZERO
    return read(run, pair.x), read(run, out.x), steps
