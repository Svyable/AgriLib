"""Small independent integer regressions for the reporting recurrence."""
from itertools import permutations, product
from collections import defaultdict


def value(items, budget):
    if not items:
        return 0
    (fee, gain), *tail = items
    skip = value(tail, budget)
    return skip if fee > budget else max(skip, gain + value(tail, budget - fee))


def pooled(yields, labels):
    net = defaultdict(int)
    for y, label in zip(yields, labels):
        net[label] -= y  # target zero, unit weights
    return sum(max(0, d) for d in net.values())


def main():
    labels = [0, 0, 1, 1, 2, 2]
    masks = list(product([0, 1], repeat=3))
    cases = 0
    for ys in product([-2, 0, 1], repeat=6):
        base = pooled(ys, labels)
        gains = [min(sum(max(0, -y) for y in ys[j:j+2]),
                     sum(max(0, y) for y in ys[j:j+2])) for j in range(0, 6, 2)]
        recovered = {}
        for mask in masks:
            reports = [(b, bool(mask[b] and y < 0)) for b, y in zip(labels, ys)]
            recovered[mask] = pooled(ys, reports) - base
            assert recovered[mask] == sum(g*m for g, m in zip(gains, mask))
        for fees in product([0, 1, 3], repeat=3):
            spend = {m: sum(i*j for i, j in zip(fees, m)) for m in masks}
            for k in range(5):
                opt = max(recovered[m] for m in masks if spend[m] <= k)
                assert value(list(zip(fees, gains)), k) == opt
                if fees == (1, 1, 1):
                    assert opt == sum(sorted(gains, reverse=True)[:k])
                cases += 1
    for items in permutations([(3, 7), (2, 4), (2, 4)]):
        assert value(items, 4) == 8
    print(cases, 'budget scenarios passed')


if __name__ == '__main__':
    main()
