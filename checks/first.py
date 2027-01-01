"""First nonempty internal batch on implicit full trees. No wall-time claims."""
# SPDX-License-Identifier: MIT
from baseline import Full, sibling_baseline, left_before_right, hierarchy, radix
from schedule import produce, race
from test import Initial


class Observed(Full):
    timeout_work = 0

    def note(self, k, kind, a, b=None, B=None):
        if kind == "timeout":
            self.timeout_work += 2*(self.F+B)


def first(events):
    time = 0
    for kind, arg in events:
        if kind == "pay":
            time += arg
        elif kind == "batch" and arg:
            return time
        elif kind not in ("open", "close", "race"):
            raise ValueError(kind)
    raise ValueError("no batch")


def sibling_first(api):
    """Iterative execution to the first batch for the uniform full oracle.

    Both orders agree since every completed sibling race ties. Use the
    step API, advancing both jobs for every round. Avoid a deep chain of
    nested Python generators forwarding millions of individual charges.
    """
    x = api.root
    cap = api.F + ((api.depth*api.F + api.g-1)//api.g)*api.g
    steps = 0
    while not api.leaf(x):
        a, b = api.children(x)
        side, n, result = race(Initial(api), a, b, cap)
        steps += api.F + 2*n
        if side == 0:
            assert result
            return steps
        assert side == 2
        x = a
    raise ValueError("unexpected leaf")


def main():
    if not __debug__:
        raise RuntimeError("Use Python without -O")
    print("d  joint  BFW  v1-p2  v1-growing-p  growing-double-timeout")
    for p in (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11):
        d = 2**p - 1
        a = first(produce(Initial(Full(d))))
        b = sibling_first(Full(d))
        if d <= 255:
            assert b == first(sibling_baseline(Full(d)))
            assert b == first(left_before_right(Full(d)))
        L = radix(2, d)
        v1 = first(hierarchy(Full(d), 2, L, L))
        api = Observed(d)
        old = first(hierarchy(api, p, 2, 1))
        assert a <= (72*d+48)
        if p in (5, 8, 11):
            assert (old, api.timeout_work) == {5: (795, 508), 8: (10199, 7406),
                                               11: (107591, 84348)}[p]
        print(d, a, b, v1, old, api.timeout_work, sep="  ")


if __name__ == "__main__":
    main()
