"""First nonempty batch on implicit full trees. Does not run the whole tree."""
# SPDX-License-Identifier: MIT
from simulate import hierarchy, sibling_baseline, radix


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


def first(events):
    time = 0
    for kind, arg in events:
        if kind == "pay":
            time += arg
        elif kind == "batch" and arg:
            return time
        else:
            raise ValueError("full tree produced an unexpected event")
    raise ValueError("no batch")


def main():
    print("depth  sibling  p2-constant  p2-linear  p3-constant  p3-linear")
    for d in (8, 15, 35, 63, 99, 143, 195, 255):
        api = Full(d)
        row = [d, first(sibling_baseline(api))]
        for p in (2, 3):
            L = radix(p, d)
            row += [first(hierarchy(api, p, L, b)) for b in (L, 1)]
        print("  ".join(map(str, row)))


if __name__ == "__main__":
    main()
