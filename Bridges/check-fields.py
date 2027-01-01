#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
"""Exact control for Bridges/WholeFields.lean: python3 -I Bridges/check-fields.py /path/to/EnergyLib

Prices come from EnergyLib's calculator. Every plan of whole fields is enumerated here, and split
plans are sampled, so neither the Lean proof nor the calculator is trusted.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(sys.argv[1]).resolve() / "scripts"))
from price_certificate import OutOfDomain, solve


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def fits(need, limit, plan):
    return all(dot(row, plan) <= b for row, b in zip(need, limit))


def shadow_bound(margin, need, limit, price):
    return dot(price, limit) + sum(
        max(F(0), m - sum(p * row[c] for p, row in zip(price, need))) for c, m in enumerate(margin))


rng = random.Random(17)
farms = 0
for resources, fields, count in ((1, 8, 150), (2, 8, 150), (3, 8, 100)):
    for _ in range(count):
        sale = [rng.randint(3, 20) for _ in range(fields)]
        cost = [rng.randint(0, 9) for _ in range(fields)]
        margin = [s - c for s, c in zip(sale, cost)]
        need = [[rng.randint(0, 9) for _ in range(fields)] for _ in range(resources)]
        limit = [rng.randint(0, 24) for _ in range(resources)]
        V = max(1, max(margin))
        split, price = solve(margin, need, limit)
        bound = shadow_bound(margin, need, limit, price)
        best = max(dot(margin, z) for z in product((0, 1), repeat=fields) if fits(need, limit, z))
        assert fits(need, limit, split) and all(0 <= x <= 1 for x in split)
        assert best <= dot(margin, split) <= bound < best + resources * V
        for _ in range(5):
            z = [F(rng.randint(0, 4), 4) for _ in range(fields)]
            if fits(need, limit, z):
                assert dot(margin, z) <= bound
        farms += 1

# The worked example four_fields.
margin = [s - c for s, c in zip([20, 12, 15, 9], [7, 7, 8, 5])]
need, limit, half = [[2, 4, 5, 4], [9, 6, 3, 4]], [12, 18], F(1, 2)
split = [1, half, 1, F(3, 4)]
assert fits(need, limit, split) and dot(margin, split) == F(51, 2)
assert shadow_bound(margin, need, limit, [half, half]) == F(51, 2)
assert max((dot(margin, z), z) for z in product((0, 1), repeat=4)
           if fits(need, limit, z)) == (25, (1, 1, 1, 0))

# A field that frees water for the others, like a catchment, is outside the theorem.
refused = 0
for bad in (([5], [[-1]], [1]), ([5], [[1]], [-1]), ([5.5], [[1]], [1]), ([5, 6], [[1]], [1])):
    try:
        solve(*bad)
    except OutOfDomain:
        refused += 1
assert refused == 4
print(f"{farms} farms, the worked example and {refused} refusals: ok")
