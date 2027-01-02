#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
"""Exact control for Bridges/SurveyedLift.lean: python3 -I Bridges/check-lift.py

Nothing here uses the theorem on networks. The first part searches all pairs of fields on a grid of
whole numbers for two that can leave the same record. The second part plays the rule that a surveyor
can use by hand, the middle value of separate routes, against planted blunders. Heights are in
millimetres or in multiples of the error of a good sight, and all numbers are exact.
"""
from fractions import Fraction as F
from itertools import combinations, product
import random


class OutOfDomain(ValueError):
    pass


def widest(stations, sights, blunders, error, reach):
    """Largest difference of the lift from station 1 to station 0 between two fields that can leave
    the same record, with heights that differ by at most `reach`. Sights err by at most `error`."""
    cost = {}
    for gap in range(-2 * reach, 2 * reach + 1):
        bad = {(abs(y - gap) > error, abs(y) > error) for y in range(-2 * reach, 2 * reach + 1)}
        cost[gap] = [p for p in bad
                     if not any(q != p and q[0] <= p[0] and q[1] <= p[1] for q in bad)]
    best = 0
    for others in product(range(-reach, reach + 1), repeat=stations - 1):
        d = [others[0], 0, *others[1:]]
        if d[0] <= best:
            continue
        counts = {(0, 0)}
        for a, b in sights:
            counts = {(i + p, j + q) for i, j in counts for p, q in cost[d[a] - d[b]]
                      if i + p <= blunders and j + q <= blunders}
        if counts:
            best = d[0]
    return best


def middle(routes, blunders):
    """The middle value of the lifts along routes that share no sight. Each route is a list of
    sighted rises from the source to the field."""
    if isinstance(blunders, bool) or not isinstance(blunders, int) or blunders < 0:
        raise OutOfDomain("the number of blunders must be a whole number, zero or more")
    if len(routes) < 2 * blunders + 1:
        raise OutOfDomain("too few separate routes for so many blunders")
    for rise in (r for route in routes for r in route):
        if isinstance(rise, bool) or not isinstance(rise, (int, F)):
            raise OutOfDomain("heights must be exact numbers")
    if not all(routes):
        raise OutOfDomain("a route needs a sight")
    totals = sorted(sum(route) for route in routes[:2 * blunders + 1])
    return totals[blunders]


def main():
    rng = random.Random(3)

    # All pairs sighted, one blunder: four stations repair it and the lift is known within two
    # errors, so two fields with the same record differ by at most four. Three stations do not.
    four = list(combinations(range(4), 2))
    for error in (1, 2):
        assert widest(4, four, 1, error, 4 * error + 1) == 4 * error
    assert widest(4, four, 0, 1, 5) == 2
    assert widest(3, list(combinations(range(3), 2)), 1, 1, 9) == 9
    # One closed loop: the difference is as large as the grid allows.
    for stations in (3, 4, 5):
        loop = [(a, (a + 1) % stations) for a in range(stations)]
        assert widest(stations, loop, 1, 1, 6) == 6
    print("Common records: 4 errors for four stations, no limit for three stations or a loop")

    # The middle of three separate routes, with at most one blunder anywhere.
    worst = F(0)
    for _ in range(20000):
        size = rng.choice([4, 5, 6])
        blunders = rng.choice([0, 1]) if size < 6 else rng.choice([0, 1, 2])
        heights = [F(rng.randint(-20000, 20000)) for _ in range(size)]
        sight = {(a, b): heights[a] - heights[b] + 50 * F(rng.randint(-2, 2), 2)
                 for a, b in product(range(size), repeat=2) if a < b}
        for pair in rng.sample(sorted(sight), blunders):
            sight[pair] += rng.choice([-1000, -300, 101, 1000, 10000])

        def rise(a, b):
            return sight[a, b] if a < b else -sight[b, a]

        routes = [[rise(0, 1)]] + [[rise(0, w), rise(w, 1)] for w in range(2, size)]
        routes = routes[:2 * blunders + 1] if blunders else routes[:1]
        off = abs(middle(routes, blunders) - (heights[0] - heights[1]))
        assert off <= (50 if blunders == 0 else 100), (off, blunders)
        worst = max(worst, off)
        # A pump for `limit` is approved if the middle value is at most `limit - 100`.
        limit = heights[0] - heights[1] + rng.choice([-50, -1, 0, 50, 199, 200, 300])
        approved = middle(routes, blunders) <= limit - 100
        assert not (approved and heights[0] - heights[1] > limit)
        assert approved or heights[0] - heights[1] > limit - 200
    assert worst == 100
    print("Middle of separate routes: 20000 surveys, never off by more than 100 mm, 100 attained")

    # The worked example of SurveyedLift.md.
    assert middle([[12940], [5030, 6990], [3980, 8050]], 1) == 12030

    for call in (lambda: middle([[1], [2]], 1), lambda: middle([[1], [2], [3]], -1),
                 lambda: middle([[1], [2], [3]], True), lambda: middle([[1], [2.0], [3]], 1),
                 lambda: middle([[1], [], [3]], 1)):
        try:
            call()
        except OutOfDomain:
            continue
        raise AssertionError("input outside the hypotheses was accepted")
    print("Input outside the hypotheses is refused")


if __name__ == "__main__":
    main()
