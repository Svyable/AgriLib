"""Compare price certificates with every budget-line crossing for three labels."""
from fractions import Fraction as Q
from itertools import product

def verify(c, v, k):
    def total(m, w):
        return sum(a for i, a in enumerate(w) if m >> i & 1)

    pts = [(total(m, c), total(m, v)) for m in range(8)]
    hard = max(y for x, y in pts if x <= k)
    best = max([Q(hard)] + [
        y + Q((k-x)*(z-y), a-x)
        for x, y in pts for a, z in pts if x <= k < a])
    prices = [Q(0)] + [Q(y, x) for x, y in zip(c, v) if x]
    dual = min(p*k + sum(max(0, y-p*x) for x, y in zip(c, v)) for p in prices)
    assert best == dual
    assert best == hard or any(
        x <= k < a and (a-x)*(best-y) == (k-x)*(z-y)
        for m, (x, y) in enumerate(pts) for n, (a, z) in enumerate(pts)
        if (m | n) == n and (m ^ n).bit_count() == 1)
    assert best == hard or best < hard + max(v)
    assert max(c) > k or best <= 2*hard
    return hard, best

if __name__ == '__main__':
    cases = 0
    for fees in product([0, 1, 2, 4], repeat=3):
        for gains in product([0, 1, 2, 5], repeat=3):
            for budget in range(6):
                verify(fees, gains, budget)
                cases += 1
    assert verify([3, 2, 2], [7, 4, 4], 4) == (8, 9)
    print(cases, 'exact hard/average/dual comparisons passed')
