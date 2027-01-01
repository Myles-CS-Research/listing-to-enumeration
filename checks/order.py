"""Check how immediate internal credit compares with left-to-right reporting."""
# SPDX-License-Identifier: MIT
from collections import Counter
from simulate import Clock, audit, sibling_baseline, stress
from first import Full, first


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


def main():
    if not __debug__:
        raise RuntimeError("Use Python without -O")
    peaks = {}
    changes = Counter()
    methods = (sibling_baseline, left_before_right)
    for d, mask, mode in stress():
        ready, ordered = [audit(f(Clock(d, mask, 4, 4, mode, Counter())), mask, 10**12, 4)
                          for f in methods]
        assert ready[1] == ordered[1] and ready[0] <= ordered[0]
        if ready[0] < ordered[0]:
            changes[d] += 1
        old = peaks.get(d, (0, 0))
        peaks[d] = (max(old[0], ready[0]), max(old[1], ordered[0]))
    print("depth  ready-peak  ordered-peak  strictly-smaller")
    for d, (a, b) in sorted(peaks.items()):
        assert a == b
        print(d, a, b, changes[d], sep="  ")
    print("depth  ready-first  ordered-first")
    for d in (8, 15, 35, 63, 99, 143, 195, 255):
        a, b = (first(f(Full(d))) for f in methods)
        assert a == b
        print(d, a, b, sep="  ")


if __name__ == "__main__":
    main()
