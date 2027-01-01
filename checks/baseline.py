"""Comparison algorithms and test oracles from listing-to-enumeration v1.0.0.

An iterator here starts at round one. The new policy uses the adapter
in test.py which prepends the initial state. All comparisons use the
same oracle durations and the same output representation.
"""
# SPDX-License-Identifier: MIT
from random import Random


def radix(p, depth):
    a = 1
    while a**p <= depth:
        a += 1
    return a


def hierarchy(api, p, L, b):
    """Produce ('pay', n), ('batch', answers), ('pass', handle) events lazily."""
    F = api.F

    def expand(k, x):
        if k == 0:
            if api.leaf(x):
                task = api.start(x)
                while True:
                    yield "pay", 1
                    answers = next(task)
                    if answers is not None:
                        yield "batch", answers
                        return
            yield "pay", F
            left, right = api.children(x)
            yield "pass", left
            yield "pass", right
            return

        B = b * L**(k-1) * F

        def visit(m, root):
            if m == 0:
                yield "pass", root
                return
            pending = None
            for kind, arg in expand(k-1, root):
                if kind != "pass":
                    yield kind, arg
                    continue
                yield "pay", F
                if pending is None:
                    pending = arg
                    continue
                old = pending
                first, second = api.start(old), api.start(arg)
                for _ in range(F+B):
                    yield "pay", 2
                    left, right = next(first), next(second)
                    if left is not None:
                        api.note(k, "left", old, arg)
                        yield "batch", left
                        pending = arg
                        break
                    if right is not None:
                        api.note(k, "right", arg, old)
                        yield "batch", right
                        break
                else:
                    api.note(k, "timeout", old, arg, B)
                    pending = arg
                    yield "pay", F
                    yield from visit(m-1, old)
            if pending is not None:
                api.note(k, "flush", pending)
                yield "pay", F
                yield from visit(m-1, pending)

        yield from visit(L, x)

    yield from expand(p, api.root)


def sibling_baseline(api):
    """BFW §8.7, beta=0, with the same F and g. No extra transform ticks."""
    F, g = api.F, api.g
    cap = ((F*max(1, api.depth)+g-1)//g)*g

    def visit(x):
        if api.leaf(x):
            task = api.start(x)
            while True:
                yield "pay", 1
                answers = next(task)
                if answers is not None:
                    yield "batch", answers
                    return
        yield "pay", F
        a, b = api.children(x)
        ta, tb = api.start(a), api.start(b)
        for _ in range(F+cap):
            yield "pay", 2
            first, second = next(ta), next(tb)
            if first is not None:
                yield "batch", first
                yield from visit(b)
                return
            if second is not None:
                yield "batch", second
                yield from visit(a)
                return
        yield from visit(a)
        yield from visit(b)

    yield from visit(api.root)


def left_before_right(api):
    """BFW v2 Section 8.7, beta=0. Defer a winning right batch until the left returns."""
    F, g = api.F, api.g
    deadline = F + ((api.depth*F + g-1)//g)*g

    def visit(x):
        if api.leaf(x):
            job = api.start(x)
            while True:
                yield "pay", 1
                result = next(job)
                if result is not None:
                    yield "batch", result
                    return
        yield "pay", F
        a, b = api.children(x)
        pa, pb = api.start(a), api.start(b)
        for _ in range(deadline):
            yield "pay", 2
            left, right = next(pa), next(pb)
            if left is not None:
                yield "batch", left
                yield from visit(b)
                return
            if right is not None:
                yield from visit(a)
                yield "batch", right
                return
        yield from visit(a)
        yield from visit(b)

    yield from visit(api.root)


class Clock:
    """A deterministic finite oracle. Only its test observer reads private counts."""
    def __init__(self, depth, mask, F, g, mode, counts):
        self.root = (0, depth)
        self.depth, self.F, self.g = depth, F, g
        self._mask, self._mode = mask, mode
        self._visits = set()
        self._log = counts

    def _bits(self, x):
        base, d = x
        return (self._mask >> base) & ((1 << (1 << d))-1)

    def _duration(self, x):
        base, d = x
        n = self._bits(x).bit_count()
        speed = 1 + (base // (1 << d) + 3*d) % self.g if self._mode else self.g
        return self.F + speed*n

    def start(self, x):
        if x in self._visits:
            self._log["restarts"] += 1
        self._visits.add(x)
        for _ in range(self._duration(x)-1):
            yield None
        bits = self._bits(x)
        out = []
        while bits:
            low = bits & -bits
            out.append(x[0] + low.bit_length()-1)
            bits -= low
        yield out

    def leaf(self, x):
        return x[1] == 0

    def children(self, x):
        base, d = x
        assert d
        return (base, d-1), (base+(1 << (d-1)), d-1)

    def note(self, k, kind, a, b=None, B=None):
        # No return value. Removing this observer leaves all choices unchanged.
        self._log[kind] += 1
        if kind == "timeout":
            assert self.g * min(self._bits(a).bit_count(), self._bits(b).bit_count()) > B
            self._log[f"timeout_rank_{k}"] += 1
        elif b is not None:
            assert self._duration(a) <= self._duration(b)
            if self._bits(a).bit_count() > self._bits(b).bit_count():
                self._log["larger_first"] += 1
            if self._duration(a) == self._duration(b):
                assert kind == "left"
                self._log["ties"] += 1
        elif not self._bits(a):
            self._log["empty_flush"] += 1


class Full:
    F = g = 1

    def __init__(self, depth):
        self.depth, self.root = depth, (0, depth)

    def note(self, *args):
        pass

    def leaf(self, x):
        return x[1] == 0

    def children(self, x):
        a, d = x
        return (2*a, d-1), (2*a+1, d-1)

    def start(self, x):
        a, d = x
        t = 1 << d
        for _ in range(t):
            yield None
        yield range(a*t, (a+1)*t)


def stress():
    rng = Random(20270101)
    for d in (6, 8, 10, 12):
        width = 1 << d
        full = (1 << width)-1
        masks = [0, 1, 1 << (width-1), full, full ^ 1,
                 (1 << (width//2))-1, (1 << (width//2)) | 1, full//3]
        masks.extend(rng.getrandbits(width) for _ in range(12))
        masks.extend(rng.getrandbits(width) & rng.getrandbits(width)
                     & rng.getrandbits(width) for _ in range(12))
        for mask in masks:
            for mode in (0, 1):
                yield d, mask, mode
