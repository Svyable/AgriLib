#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
"""Exact control for Bridges/FieldProbes.lean. It does not use the theorem.

Water levels are whole numbers at points one step apart, on a row or around a circle, and change by
at most one between neighbours. For a layout of probes the script lists every field and every set of
readings, and asks whether any watering rule can be right: for each set of readings and each spot it
must not happen that one fitting field is too dry there and another has no room for the irrigation.
"""
from itertools import combinations_with_replacement, product
from math import ceil
from fractions import Fraction as F


def fields(n, ring, top):
    return [f for f in product(range(-top, top + 1), repeat=n)
            if all(abs(f[i] - f[(i + 1) % n]) <= 1 for i in range(n if ring else n - 1))]


def rule_exists(all_fields, n, probes, k, half):
    """Too dry means at most -half - 1, no room means at least half + 1, readings are exact."""
    dry_wet = [({i for i in range(n) if f[i] < -half}, {i for i in range(n) if f[i] > half})
               for f in all_fields]
    top = max(max(f) for f in all_fields)
    for y in product(range(-top, top + 1), repeat=len(probes)):
        dry, wet = set(), set()
        for f, (d, w) in zip(all_fields, dry_wet):
            if sum(v != f[p] for v, p in zip(y, probes)) <= k:
                dry |= d
                wet |= w
        if dry & wet:
            return False
    return True


tried = 0
for n, ring, half, k, most in [(4, False, 1, 0, 2), (5, False, 1, 0, 2), (3, False, 1, 1, 3),
                               (4, False, 1, 1, 3), (4, True, 1, 0, 2), (6, True, 1, 0, 2),
                               (4, True, 1, 1, 4), (3, True, 1, 1, 3), (5, False, 2, 1, 3)]:
    every = fields(n, ring, half + 1)
    for size in range(most + 1):
        for probes in combinations_with_replacement(range(n), size):
            def far(a, b):
                d = abs(a - b)
                return min(d, n - d) if ring else d
            # on whole numbers a field that is 1 too dry and one that is 1 too wet differ by 2(half+1)
            want = all(sum(far(x, p) <= half for p in probes) >= 2 * k + 1 for x in range(n))
            assert rule_exists(every, n, probes, k, half) == want, (n, ring, half, k, probes)
            tried += 1
print("Watering rules decided by listing every field and reading:", tried, "layouts")

# The worked example: room 90 - 25 - 45 = 20 mm, probes within 4 mm, 0.3 mm per metre, 330 m.
span = (F(90) - 25 - 45 - 2 * 4) / F(3, 10)
assert span == 40
places = ceil(F(330) / span)
assert (places, 3 * places, ceil(3 * F(330) / span)) == (9, 27, 25)


def times_covered(x, spots, ring):
    d = [abs(x - s) for s in spots]
    return sum((min(v, 330 - v) if ring else v) <= span / 2 for v in d)


def worst(spots, ring):
    ends = {F(0), F(330)}
    for s in spots:
        for t in (s - span / 2, s + span / 2):
            ends.add(t % 330 if ring else min(max(t, F(0)), F(330)))
    ends = sorted(ends)
    points = ends + [(a + b) / 2 for a, b in zip(ends, ends[1:])]
    return min(times_covered(x, spots, ring) for x in points)


row = [F(330) * (2 * j + 1) / 18 for j in range(9) for _ in range(3)]
assert worst(row, False) == 3 and worst(row[1:], False) == 2
assert worst([F(330) * j / 25 for j in range(25)], True) == 3
assert worst([F(330) * j / 24 for j in range(24)], True) == 2
# 25 probes spread evenly along the row leave the ends short
assert worst([F(330) * (2 * j + 1) / 50 for j in range(25)], False) < 3
print("Row of 330 m: 27 probes at nine places. Circle of 330 m: 25 probes, and 24 even ones fail")
