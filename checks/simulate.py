"""Reference interpreter and exact finite checks. Python 3.10+, standard library.
The scheduler sees the step interface, never the masks or the number of answers.
Times are integer charges. Python runtime and interpreter bookkeeping are excluded.
"""
# SPDX-License-Identifier: MIT
from collections import Counter
from random import Random
import json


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


def audit(stream, mask, start, gap):
    elapsed = excess = 0
    seen = set()
    times = []
    for tag, value in stream:
        if tag == "pay":
            elapsed += value
            excess = max(excess, elapsed-gap*len(seen))
            assert excess <= start
        else:
            assert tag == "batch", "a pass escaped the root"
            for item in value:
                assert item not in seen and mask & (1 << item)
                seen.add(item)
                times.append(elapsed)
    assert len(seen) == mask.bit_count()
    assert all(time <= start+(i+1)*gap for i, time in enumerate(times))
    assert elapsed <= start+len(times)*gap
    return excess, elapsed


def instance(depth, mask, F, g, mode, p, q, b, counts):
    L = q*b
    assert p > 0 and L**p > depth and 1 <= g <= F
    api = Clock(depth, mask, F, g, mode, counts)
    C = 3*48**p
    return audit(hierarchy(api, p, L, b), mask, C*b*L**p*F, C*q*g)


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


def main():
    if not __debug__:
        raise RuntimeError("Use Python without -O")
    small = runs = 0
    tiny = Counter()
    for d in range(5):
        L = radix(2, d)
        for mask in range(1 << (1 << d)):
            small += 1
            for q, b in ((1, L), (L, 1)):
                instance(d, mask, 4, 4, 1, 2, q, b, tiny)
                runs += 1
    assert (small, runs) == (65814, 131628)
    # A full run can win even with the larger answer set.
    class FastLeft(Clock):
        def _duration(self, x):
            if x[1] == 1:
                return (6, 8)[x[0] // 2]
            return super()._duration(x)

    pair = Counter()
    witness = FastLeft(2, 0b0111, 4, 4, 0, pair)
    test_stream = list(hierarchy(witness, 2, 2, 2))
    assert next(xs for tag, xs in test_stream if tag == "batch") == [0, 1]
    assert pair["larger_first"] == 1
    # Check that comparison against the raw mask detects actual faults.
    def rejected(events, mask, start=10000):
        try:
            audit(events, mask, start, 1)
        except AssertionError:
            return
        raise AssertionError("bad stream passed")

    # Both children time out at level one. Losing the pending pair omits two answers.
    full = Clock(2, 15, 1, 1, 0, Counter())
    flow = list(hierarchy(full, 2, 3, 1))
    assert all(full._duration(h) > 2 for h in full.children(full.root))
    audit(flow, 15, 10000, 1)
    rejected([(tag, xs) for tag,xs in flow if tag != "batch" or not set(xs) & {2,3}], 15)
    rejected(test_stream + [("batch", [0])], 7)
    # A total-time bound is compatible with a long initial silence.
    rejected([("pay", 1025), ("batch", list(range(1024)))], (1 << 1024)-1, 100)
    # Vary the envelopes, including unit and non-divisible ratios.
    for F, g in ((1, 1), (13, 3), (57, 1), (19, 17)):
        for d in (0, 1, 4, 8, 13):
            for mask in (0, 1, (1 << (1 << d))-1):
                instance(d, mask, F, g, 1, 3, 2, 2, Counter())
    maxima = {}
    events = Counter()
    stress_count = 0
    for d, mask, mode in stress():
        stress_count += 1
        row = maxima.setdefault(d, {})
        api = Clock(d, mask, 4, 4, mode, Counter())
        raw = audit(sibling_baseline(api), mask, 10**12, 4)
        row["BFW"] = max(row.get("BFW", 0), raw[0])
        for p in (1, 2, 3, 4):
            L = radix(p, d)
            for q, b in [(1, L), (L, 1)] + ([(2, 2)] if p == 2 else []):
                label = f"p{p}-" + ("constant" if q == 1 else "linear" if b == 1 else "middle")
                # Use a common slope for the table. Check the proven bound separately.
                clock = Clock(d, mask, 4, 4, mode, events)
                val, _ = audit(hierarchy(clock, p, q*b, b), mask, 10**12, 4)
                row[label] = max(row.get(label, 0), val)
                instance(d, mask, 4, 4, mode, p, q, b, Counter())
    assert stress_count == 256 and events["larger_first"] and events["timeout_rank_2"]
    print(json.dumps(dict(small=small, endpoint_runs=runs, stress=stress_count,
                          stress_schedules=9, varied_envelopes=60, negative_controls=3,
                          tiny=tiny, events=events, max_excess_at_slope_4=maxima),
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
