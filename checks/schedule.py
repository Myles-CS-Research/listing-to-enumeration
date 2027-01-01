"""Reference control flow for the joint endpoint. Python 3.10+.

The listing iterator yields None while running and one sequence at halt.
The first yield describes round zero. Only 'pay' and 'batch' correspond
to charged trace events. 'open', 'close' and 'race' are audit annotations.
The code models charges, not Python running time.
"""
# SPDX-License-Identifier: MIT


def race(api, a, b, cap):
    """Alternate fresh simulations. Never read the loser's answers."""
    left, right = api.start(a), api.start(b)
    for i in range(cap+1):
        x, y = next(left), next(right)
        if x is not None:
            return 0, i, x
        if y is not None:
            return 1, i, y
    return 2, cap, None


def produce(api):
    """An explicit stack. Markers allow checking each nested contract."""
    F = api.F
    stack = [("block", api.root, 1, 1)]
    while stack:
        frame = stack.pop()
        if frame is None:
            yield "close", None
            continue
        kind, x, m, r = frame
        yield "open", frame
        stack.append(None)
        cap = F + 2*m*F
        if kind == "block":
            side, n, batch = race(api, x, x, cap)
            yield "pay", 2*n
            yield "race", (x, x, m, side, n)
            if side == 0:
                yield "batch", batch
            else:
                stack.append(("body", x, m, m))
            continue
        if api.leaf(x):
            for n, batch in enumerate(api.start(x)):
                if batch is not None:
                    yield "pay", n
                    yield "batch", batch
                    break
            continue
        yield "pay", F
        a, b = api.children(x)
        side, n, batch = race(api, a, b, cap)
        yield "pay", 2*n
        yield "race", (a, b, m, side, n)
        if side == 2:
            small = (m+1)//2
            stack.append(("block", b, 2*m, 2*m))
            stack.append(("block", a, small, small))
        else:
            yield "batch", batch
            y = b if side == 0 else a
            if r == 1:
                stack.append(("block", y, 2*m, 2*m))
            else:
                stack.append(("body", y, m, r-1))
