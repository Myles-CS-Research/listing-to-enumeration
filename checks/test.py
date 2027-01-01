"""Check every full trace and every nested contract on finite oracles.

Run with python -B test.py. Only standard-library modules are used.
The observer sees the truth, the policy sees a step interface.
"""
# SPDX-License-Identifier: MIT
from bisect import bisect_left
from collections import Counter
from random import Random
import json

from baseline import Clock, stress, sibling_baseline, left_before_right, hierarchy, radix
from schedule import produce


class Initial:
    """Adapt a positive-time simulator to include a round-zero poll."""
    def __init__(self, base):
        self.base = base
        self.F, self.root = base.F, base.root
        self.leaf, self.children = base.leaf, base.children

    def start(self, x):
        yield None
        yield from self.base.start(x)


class Mask(Clock):
    def truth(self, x):
        bits = self._bits(x)
        while bits:
            low = bits & -bits
            yield x[0] + low.bit_length()-1
            bits -= low


class Sparse:
    """Truth represented by sorted integers, so d can be large."""
    def __init__(self, depth, items, F=1, g=1):
        self.depth, self.root, self.F, self.g = depth, (0, depth), F, g
        self._items = sorted(set(items))
        assert not self._items or 0 <= self._items[0] <= self._items[-1] < 1 << depth

    def _range(self, x):
        b, h = x
        return bisect_left(self._items, b), bisect_left(self._items, b+(1 << h))

    def truth(self, x):
        a, b = self._range(x)
        return self._items[a:b]

    leaf, children = Clock.leaf, Clock.children

    def _duration(self, x):
        a, b = self._range(x)
        return self.F + self.g*(b-a)

    def start(self, x):
        for _ in range(self._duration(x)-1):
            yield None
        yield self.truth(x)


def audit(world, events, counts):
    """Compare with raw subtree sets independently of the listing order."""
    F, g, d = world.F, world.g, world.depth
    opened, printed, seen = [], [], set()
    S, G = (72*d+48)*F, 256*g
    work = peak = trace_size = 0
    first = last = None
    for tag, data in events:
        if tag == "open":
            kind, x, m, r = data
            assert 1 <= r <= m and kind in ("block", "body")
            counts[kind] += 1
            counts["max_scale"] = max(counts["max_scale"], m)
            opened.append([data, work, len(printed), work-G*len(printed)])
        elif tag == "close":
            (kind, x, m, r), start, offset, top = opened.pop()
            h = x[1]
            assert set(printed[offset:]) == set(world.truth(x))
            v = g*(len(printed)-offset)
            if kind == "block":
                limit = (72*h+48*m)*F
                end = 2*F - 160*min(m*F, v)
            else:
                limit = (72*h+96*m-60*r)*F
                end = (2+3*r)*F - 160*min(2*m*F, v)
            assert top - (start-G*offset) <= limit
            assert work-start-256*v <= end
            if opened:
                opened[-1][3] = max(opened[-1][3], top)
        elif tag == "pay":
            assert data >= 0
            trace_size += 1
            work += data
            peak = max(peak, work-G*len(printed))
            opened[-1][3] = max(opened[-1][3], work-G*len(printed))
            assert peak <= S
        elif tag == "batch":
            trace_size += 1
            if not data:
                counts["empty_batch"] += 1
            for y in data:
                if first is None:
                    first = work
                last = work
                assert y not in seen and work <= S+G*(len(printed)+1)
                seen.add(y)
                printed.append(y)
        elif tag == "race":
            a, b, m, side, n = data
            cap = F + 2*m*F
            x, y = world._duration(a), world._duration(b)
            va, vb = g*len(list(world.truth(a))), g*len(list(world.truth(b)))
            assert 0 <= x <= F+va and 0 <= y <= F+vb
            assert n == min(x, y, cap)
            assert side == (2 if min(x, y) > cap else int(x > y))
            if side == 2:
                assert min(va, vb) > 2*m*F
                counts["probe_timeout" if a == b else "fork"] += 1
            elif a != b:
                counts["sibling_win"] += 1
                if (va if side == 0 else vb) > (vb if side == 0 else va):
                    counts["larger_first"] += 1
                if x == y:
                    counts["tie"] += 1
                if opened[-1][0][-1] == 1:
                    counts["upgrade"] += 1
        else:
            raise ValueError(tag)
        assert trace_size <= 2 + 4*work
    assert not opened and seen == set(world.truth(world.root))
    assert work <= S + G*len(printed)
    counts["instances"] += 1
    return first, peak, work, 0 if last is None else work-last


def baseline_audit(world, events):
    work = peak = 0
    first = None
    printed = set()
    for kind, arg in events:
        if kind == "pay":
            work += arg
            peak = max(peak, work - 256*world.g*len(printed))
        else:
            assert kind == "batch"
            for y in arg:
                if first is None:
                    first = work
                assert y not in printed
                printed.add(y)
    assert printed == set(world.truth(world.root))
    return first, peak, work


def compare():
    log = Counter()
    maxes, data = {}, Counter()
    for d, mask, mode in stress():
        def world():
            return Mask(d, mask, 4, 4, mode, Counter())
        ours = world()
        a = audit(ours, produce(Initial(ours)), log)
        L = radix(2, d)
        other = [baseline_audit(world(), f(world())) for f in (
            sibling_baseline, left_before_right, lambda api: hierarchy(api, 2, L, L))]
        assert other[0][2] == other[1][2] and other[0][1] <= other[1][1]
        if a[0] is not None:
            for label, base in zip(("ready", "ordered", "v1"), other):
                cmp = "earlier" if a[0] < base[0] else "same" if a[0] == base[0] else "later"
                data[label+"_"+cmp] += 1
        else:
            data["empty"] += 1
        row = maxes.setdefault(d, {})
        for name, vals in zip(("joint", "ready", "ordered", "v1"), [a, *other]):
            for k, v in zip(("first", "peak", "work", "tail"), vals):
                if v is not None:
                    row[name+"_"+k] = max(row.get(name+"_"+k, 0), v)
    assert log["instances"] == 256 and log["fork"] and log["upgrade"]
    return dict(events=log, maxima=maxes, first_comparison=data)


def deep():
    # Roots may have thousands of leading unary decisions before a dense subtree.
    log = Counter()
    rows = []
    for d, items in ((2047, []), (2047, [1 << 2046]), (2047, range(1024)),
                     (2047, range(8192)), (2047, [1 << i for i in range(2047)]),
                     (255, [i << 248 for i in range(128)]),
                     (255, [(i << 248)+j for i in range(128) for j in range(16)])):
        w = Sparse(d, items)
        rowlog = Counter()
        res = audit(w, produce(Initial(w)), rowlog)
        rows.append((d, len(items), *res, rowlog["max_scale"], rowlog["fork"]))
        log.update(rowlog)
    assert log["fork"] and log["upgrade"]
    return rows


def challenge():
    class FastLeft(Mask):
        def _duration(self, x):
            if x[1] == 1:
                return (6, 8)[x[0]//2]
            return super()._duration(x)

    w = FastLeft(2, 7, 4, 4, 0, Counter())
    log = Counter()
    stream = list(produce(Initial(w)))
    audit(w, stream, log)
    assert log["larger_first"] == 1
    assert next(v for k, v in stream if k == "batch") == [0, 1]

    # Use the tighter time bound f+g*t at every handle, with s=1.
    class Decomposed(Mask):
        def _duration(self, x):
            t = self._bits(x).bit_count()
            f = self.F - self.g - 1
            if x[1] == self.depth-1:
                n = 6 if self.F == 13 and x[0] == 0 else 8
                assert n <= f+self.g*t
                return n
            return f+self.g*t

    z = Decomposed(3, 0b10111, 13, 10, 0, Counter())
    probe_log = Counter()
    lit = audit(z, produce(Initial(z)), probe_log)
    assert probe_log["larger_first"] == 1 and lit[0] == 103
    z = Decomposed(4, 63, 19, 10, 0, Counter())
    silent = audit(z, produce(Initial(z)), Counter())
    assert silent == (149, 149, 165, 16)

    # A nonempty winner and an empty loser are allowed to tie at F.
    class LateEmpty(Mask):
        def _duration(self, x):
            return self.F if x[1] == 2 else super()._duration(x)

    z = LateEmpty(3, 7, 4, 4, 0, Counter())
    end = audit(z, produce(Initial(z)), Counter())
    assert end == (36, 36, 44, 8)
    # One singleton winner followed by a long unary chain. A check that
    # stops at the first answer would miss the peak of the net work.
    z = Sparse(2047, [0]+[(1 << 2046)+i for i in range(8192)])
    late = audit(z, produce(Initial(z)), Counter())
    assert late[1] > late[0]+20000

    class Free(Sparse):
        # Stress only the abstract clock. A real print still costs O(g).
        def _duration(self, x):
            return 0 if x[1] < 4 else super()._duration(x)

        def start(self, x):
            for _ in range(self._duration(x)):
                yield None
            yield self.truth(x)

    for items in ([], [0], list(range(16))):
        f = Free(4, items)
        audit(f, produce(f), Counter())
    for x in ([], [0]):
        f = Free(0, x)
        audit(f, produce(f), Counter())

    def rejected(world, bad):
        try:
            audit(world, bad, Counter())
        except AssertionError:
            return
        raise AssertionError("missed a negative control")

    # Missing and duplicated answers, excess work before the first answer
    # and after the last, and stopping one side of a double timeout.
    rejected(w, [(k, v) for k, v in stream if k != "batch" or not v])
    i = next(i for i, e in enumerate(stream) if e[0] == "batch")
    rejected(w, stream[:i]+[stream[i]]+stream[i:])
    rejected(w, stream[:i]+[("pay", 5000)]+stream[i:])
    rejected(w, stream[:-1]+[("pay", 5000)]+stream[-1:])
    w = Sparse(4, range(16))
    full = list(produce(Initial(w)))
    rejected(w, [(k, v) for k, v in full if k != "batch" or not set(v) & set(range(8, 16))])
    return dict(larger_first=1, zero_time_cases=5, rejected=5, late_empty=end, late_peak=late,
                source_inversion=lit, source_tail=silent)


def main():
    if not __debug__:
        raise RuntimeError("Use Python without -O")
    small = Counter()
    for d in range(5):
        for mask in range(1 << (1 << d)):
            w = Mask(d, mask, 4, 4, 1, Counter())
            audit(w, produce(Initial(w)), small)
    assert small["instances"] == 65814
    varied = Counter()
    rng = Random(20270102)
    for F, g in ((1, 1), (13, 3), (57, 1), (19, 17), (3, 2)):
        for d in (0, 1, 4, 8, 12):
            for mask in (0, (1 << (1 << d))-1, rng.getrandbits(1 << d)):
                w = Mask(d, mask, F, g, 1, Counter())
                audit(w, produce(Initial(w)), varied)
    assert varied["instances"] == 75
    print(json.dumps(dict(small=small, varied=varied, stress=compare(),
                          challenges=challenge(), deep=deep()),
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
