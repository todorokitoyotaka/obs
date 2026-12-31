"""WHNF observations on closed SKI terms. An application is a pair (f, x)."""

from __future__ import annotations

from dataclasses import dataclass
from typing import NamedTuple

Term = str | tuple["Term", "Term"]
ARITY = {"S": 3, "K": 2, "I": 1}


class Observation(NamedTuple):
    head: str  # combinator and number of supplied arguments, or "cut"
    steps: int


def tree(term: Term, fuel: int) -> Observation:
    """Call by name. Immutable subtrees can be referenced twice, never updated."""
    args = []
    for steps in range(fuel + 1):
        while isinstance(term, tuple):
            term, x = term
            args.append(x)
        if len(args) < ARITY[term]:
            return Observation(term + str(len(args)), steps)
        if steps == fuel:
            return Observation("cut", steps)
        if term == "I":
            term = args.pop()
        elif term == "K":
            term = args.pop()
            args.pop()
        else:
            f, g, x = args.pop(), args.pop(), args.pop()
            term = (f, x)
            args.append((g, x))
    raise ValueError("negative fuel")


@dataclass(slots=True, eq=False)
class Cell:
    left: Cell | str
    right: Cell | str | None  # None marks an indirection through left


def build(term: Term) -> Cell | str:
    # Fresh application cells per syntactic occurrence, even for equal inputs.
    if isinstance(term, str):
        return term
    return Cell(build(term[0]), build(term[1]))


def graph(term: Term, fuel: int) -> Observation:
    """Call by need. Only S introduces sharing. One step per SKI contraction."""
    node = build(term)
    spine = []
    for steps in range(fuel + 1):
        while isinstance(node, Cell):
            if node.right is not None:
                spine.append(node)
            node = node.left
        if len(spine) < ARITY[node]:
            return Observation(node + str(len(spine)), steps)
        if steps == fuel:
            return Observation("cut", steps)

        # Update only the saturated prefix. Keep any extra applications.
        root = spine.pop()
        first = root.right
        if node == "K":
            root = spine.pop()
        if node == "S":
            second = spine.pop().right
            root = spine.pop()
            x = root.right
            root.left, root.right = Cell(first, x), Cell(second, x)
        else:
            root.left, root.right = first, None
        node = root
    raise ValueError("negative fuel")
