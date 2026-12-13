"""Exact finite reduction for the all-degree theorem. Python 3.10+, no dependencies."""
from itertools import product

ENDS = [(0, 0), (1, 0), (2, 0), (3, 0), (0, 1), (0, 2)]
FIELDS = [2, 3, 4, 5, 7, 8, 9, 11, 13]  # all prime powers below 16
EXCEPTIONS = {
    # q, d, j, a, b, L, required weight
    (4, 22, 4, 2, 0, 3, 3),
    (4, 24, 4, 3, 0, 3, 3),
    (7, 32, 6, 1, 0, 5, 12),
    (7, 34, 6, 2, 0, 5, 12),
    (8, 44, 8, 1, 0, 7, 7),
    (8, 46, 8, 2, 0, 7, 6),
    (9, 44, 8, 1, 0, 7, 16),
    (9, 51, 9, 0, 1, 8, 7),
    (11, 56, 10, 1, 0, 9, 18),
}


def candidates(q, d):
    """Yield (k, l, missing, weight). Collapse residual pairs with the same cost."""
    for k in range(min(q, d // 5) + 1):
        for l in range(min(q - 1, (d - 5 * k) // 6) + 1):
            r = d - 5 * k - 6 * l
            if r == 5 or r >= 7:
                yield (k, l, 0, (q - k) * (q - 1 - l))
            elif k == 0 and r != 1:
                missing = 2 if r == 0 else 1
                yield (k, l, missing, q * (q - 1 - l + missing))


def minimum(q, d):
    return min(w for _, _, _, w in candidates(q, d))


def closed(q, d):
    """Minimum support for q a prime power, d >= 2."""
    if d < 2 or q < 2:
        raise ValueError("requires q >= 2, d >= 2")
    l0 = (d - 5) // 6 - int(d % 6 == 0)
    U = q * max(0, q - 1 - l0)
    if d < 10:
        return U
    m = (d - 5) // 5
    V = max(0, q - m + 1) * (q - 2) if d % 5 == 1 else max(0, q - m) * (q - 1)
    return min(U, V)


def maximum(q, d):
    return q * q + q + 1 - closed(q, d)


def estimates(q, a, b, L, j, r):
    h = r // 6 - int(r % 6 == 1)
    c = int(r == 0 and j > 0)
    if b == 0:
        c += max(1, q - min(L, j // 2))
    elif j > 0 and r in (0, 2, 4):
        c += max(0, q - 1 - j // 2)
    if a == 0:
        c += max(1, q - min(L, j // 3))
    elif j > 0 and r in (0, 3):
        c += max(0, q - 1 - j // 3)
    return (c + q * max(q - 1 - L, 0),
            c + max(0, q - j) * max(0, q - 1 - h))


def run():
    for q in range(2, 60):
        for d in range(2, 6*q+20):
            if closed(q, d) != minimum(q, d):
                raise ValueError(("closed formula", q, d))
    print("Closed form agrees with direct minimization through q = 59, d = 6q+19.")
    failures = set()
    count = 0
    for (a, b), L in product(ENDS, range(12)):
        d = 2 * a + 3 * b + 6 * L
        if d == 0:
            continue
        for j in range(d // 5 + 1):
            r = d - 5 * j
            if r == 1:
                continue
            count += 1
            args = (a, b, L, j, r)
            for q in FIELDS:
                D = minimum(q, d)
                if max(estimates(q, *args)) < D:
                    failures.add((q, d, j, a, b, L, D))
            # For q >= 16 all branches stabilize. Difference is affine.
            # Check the SAME lower bound against the SAME construction.
            p, u = estimates(16, *args), estimates(17, *args)
            if not any(p[i] >= v and u[i] - w >= p[i] - v
                       for (k, l, e, v), (K, H, E, w) in
                       zip(candidates(16, d), candidates(17, d), strict=True)
                       for i in (0, 1) if (k, l, e) == (K, H, E)):
                raise ValueError(("large field", d, args, p, u))
    if failures != EXCEPTIONS:
        raise ValueError(("unexpected", failures - EXCEPTIONS, "absent", EXCEPTIONS - failures))
    print(f"{count} large-field cases and {count * len(FIELDS)} small-field cases checked.")
    print("Exactly the nine rows of Boundary.md require a separate estimate.")
    for row in sorted(failures):
        print(*row)


if __name__ == "__main__":
    run()
