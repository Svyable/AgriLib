# SPDX-License-Identifier: 0BSD
"""Exact control for Bridges/FairWater.lean. Standard library only.

One canal section, farms whose harvest grows by one per unit of water up to their demand. The fair
delivery and the largest total are computed directly and compared with the statements."""
from fractions import Fraction as F
from itertools import product
import random


def fair(load, demand, limit):
    """Largest product of harvests: w = min(demand, x / load) with the water used up."""
    steps = sorted({a * d for a, d in zip(load, demand)})
    use = lambda x: sum(min(a * d, x) for a, d in zip(load, demand))
    if use(steps[-1]) <= limit:
        return list(demand)
    low = max([F(0)] + [x for x in steps if use(x) <= limit])
    free = sum(a * d > low for a, d in zip(load, demand))
    x = low + (limit - use(low)) / free
    assert use(x) == limit
    return [min(d, x / a) for a, d in zip(load, demand)]


def largest(load, demand, limit):
    """Serve the farms with the smallest losses first."""
    total = F(0)
    for a, d in sorted(zip(load, demand)):
        w = min(d, limit / a)
        total, limit = total + w, limit - a * w
    return total


def guaranteed(z, best, full, bump=F(0)):
    n, m = len(z), sum(full) / max(full)
    return (n * sum(z) + best) ** 2 >= (4 * m + bump) * best ** 2


def main():
    rng = random.Random(20270102)
    for _ in range(4000):
        n = rng.randint(1, 8)
        load = [1 + F(rng.randint(0, 12), 4) for _ in range(n)]
        demand = [F(rng.randint(1, 9)) for _ in range(n)]
        alone = max(a * d for a, d in zip(load, demand))
        limit = alone * (1 + F(rng.randint(0, 6), 12))
        w = fair(load, demand, limit)
        assert all(0 < x <= d for x, d in zip(w, demand))
        assert sum(a * x for a, x in zip(load, w)) <= limit
        assert all(n * x >= d for x, d in zip(w, demand))
        ratio = sorted(((1 / (a * x), a, d, x) for a, d, x in zip(load, demand, w)), reverse=True)
        room, change = limit, F(0)                           # largest sum of v / w over deliveries
        for _, a, d, x in ratio:
            v = min(d, room / a)
            change, room = change + v / x, room - a * v
        assert change <= n
        assert guaranteed(w, largest(load, demand, limit), demand)
    for k in range(1, 9):                                    # k head farms, k * k - k tail farms
        n = k * k
        load, demand = [F(1)] * k + [F(k)] * (n - k), [F(1)] * n
        w, best = fair(load, demand, F(k)), largest(load, demand, F(k))
        assert w == [F(1, k)] * k + [F(1, n)] * (n - k) and best == k
        assert sum(w) == F(2 * k - 1, n) * best
        assert not guaranteed(w, best, demand, F(1, 1000))
    w = fair([F(1), F(1), F(2), F(2)], [F(1)] * 4, F(2))     # three_quarters_attained
    assert w == [F(1, 2), F(1, 2), F(1, 4), F(1, 4)] and sum(w) == F(3, 2)
    start = lambda x: max(F(0), 2 * x - 1)                   # no_fair_delivery_with_startup
    grid = [F(i, 60) for i in range(61)]
    assert not any(start(x) > 0 and start(y) > 0 for x, y in product(grid, grid) if x + y <= 1)
    print("ok: 4000 canals, eight attaining canals, the worked example and the start-up crops")


if __name__ == "__main__":
    main()
