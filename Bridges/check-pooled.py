# SPDX-License-Identifier: 0BSD
"""Check primal and dual district optima by exact enumeration on tiny instances."""
from fractions import Fraction as Q
from itertools import product

def menus(values, costs):
    for bits in product([0, 1], repeat=len(costs)):
        yield (sum(v*x for v,x in zip(values,bits)),
               sum(c*x for c,x in zip(costs,bits)), bits)

def check(values, costs, cap):
    items = list(menus(values, costs))
    cheap = [a for a in items if a[1] <= cap]
    costly = [b for b in items if b[1] > cap]
    hard = max(a[0] for a in cheap)
    best = nested = hard
    for av, ac, a in cheap:
        for bv, bc, b in costly:
            q = (cap - ac) / (bc - ac)
            reward = av + q * (bv - av)
            best = max(best, reward)
            if sum(abs(i - j) for i, j in zip(a, b)) == 1:
                nested = max(nested, reward)
    def dual(p, labels, budget):
        return p * budget + sum(max(0, values[i] - p * costs[i]) for i in labels)
    prices = {Q(0)} | {Q(v,c) for v,c in zip(values,costs) if c}
    opt, price = min((dual(p, range(len(values)), cap), p) for p in prices)
    assert opt == best == nested
    left = cap
    share = [Q(0)] * len(costs)
    for i in sorted(range(len(costs)), key=lambda i: Q(values[i], costs[i] or 1), reverse=True):
        share[i] = min(Q(1), left / costs[i]) if costs[i] else Q(1)
        left -= share[i] * costs[i]
    assert sum(x * v for x,v in zip(share,values)) == best
    assert sum(0 < x < 1 for x in share) <= 1
    assert price * left == 0
    budgets = []
    for district in [0, 1]:
        idx = range(district,len(values),2)
        budget = sum(share[i] * costs[i] for i in idx)
        budgets.append(budget)
        local = sum(share[i] * values[i] for i in idx)
        assert local == dual(price, idx, budget) == min(dual(p, idx, budget) for p in prices)
    return hard, best, price, budgets

# Two districts have one report label each. The harvest deviations are
# equally likely to be +/-10 and +/-8, so the pooling losses are 5 and 4.
# Buy the first label for 2 and add the second for 4 on one draw in four.
# The hard budget gives 5, while expected funding of 3 recovers 6.
assert check((5,4), (2,4), Q(3)) == (5,6,1,[2,1])
cases = 0
for n,k in [(0,1),(2,4),(4,2)]:
    for values in product(range(k), repeat=n):
        for costs in product(range(k), repeat=n):
            for j in range(2*sum(costs)+3):
                check(values, costs, Q(j,2))
                cases += 1
print("Exact district checks passed", cases)
