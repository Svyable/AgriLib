#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
"""Exact control for Bridges/StripTrial.lean: python3 -I Bridges/check-strips.py

The smallest guaranteed error of the yield gain is found without the theorem, by exact linear
algebra: a weighted sum of the strip yields that cancels every soil trend and returns the gain has
an error of `eps` times the sum of its absolute weights, and the best one can be taken on few
strips. The result is compared with the number of strips that switch option from left to right. Then
the layout A B A is played against planted soils, gains and weighing errors. All numbers are exact.
"""
from fractions import Fraction as F
from itertools import combinations, product
import random


class OutOfDomain(ValueError):
    pass


def solve(rows, right):
    """The solution of a linear system with independent columns, or None."""
    a = [row[:] + [x] for row, x in zip(rows, right)]
    width, done = len(rows[0]), 0
    for col in range(width):
        pick = next((i for i in range(done, len(a)) if a[i][col]), None)
        if pick is None:
            return None
        a[done], a[pick] = a[pick], a[done]
        a[done] = [v / a[done][col] for v in a[done]]
        for i in range(len(a)):
            if i != done and a[i][col]:
                f = a[i][col]
                a[i] = [u - f * v for u, v in zip(a[i], a[done])]
        done += 1
    if any(row[width] for row in a[done:]):
        return None
    return [a[i][width] for i in range(width)]


def check(layout, places, degree):
    if isinstance(degree, bool) or not isinstance(degree, int) or degree < 0:
        raise OutOfDomain("the degree of the trend must be a whole number, zero or more")
    if not layout or set(layout) - set("AB"):
        raise OutOfDomain("a layout is a row of the letters A and B")
    if len(places) != len(layout) or sorted(set(places)) != list(places):
        raise OutOfDomain("strips need places of their own, from left to right")


def best_error(layout, places, degree):
    """Smallest guaranteed error for weighings within 1, with its weights. None if there is none."""
    check(layout, places, degree)
    best = None
    for size in range(1, min(len(layout), degree + 2) + 1):
        for chosen in combinations(range(len(layout)), size):
            rows = [[F(places[i]) ** j for i in chosen] for j in range(degree + 1)]
            rows.append([F(layout[i] == "A") for i in chosen])
            weights = solve(rows, [F(0)] * (degree + 1) + [F(1)])
            if weights and (best is None or sum(map(abs, weights)) < best[0]):
                best = sum(map(abs, weights)), dict(zip(chosen, weights))
    return best


def switching(layout):
    """Largest number of strips that switch option at every step."""
    return 1 + sum(a != b for a, b in zip(layout, layout[1:]))


def share(gain, cost, error):
    """The share of the land for option A, from the measured gain."""
    return max(F(0), min(F(1), (gain - cost + error) / (2 * error)))


def main():
    rng = random.Random(4)
    layouts = exact = without = 0
    for size in range(1, 7):
        for letters in product("AB", repeat=size):
            layout = "".join(letters)
            for degree in range(4):
                for places in (range(size), sorted(rng.sample(range(20), size))):
                    found = best_error(layout, list(places), degree)
                    layouts += 1
                    without += found is None
                    exact += bool(found) and found[0] == 2
                    assert found is None or found[0] >= 2
                    assert (bool(found) and found[0] == 2) == (switching(layout) >= degree + 2)
    print(f"{layouts} layouts: error 2 in {exact}, no guarantee in {without}, more in the rest")

    line = {name: best_error(name, list(range(len(name))), 1) for name in ("AB", "ABA", "AABB")}
    assert line["AB"] is None and line["ABA"][0] == 2 and line["AABB"][0] == 4
    print("On a slope: A B gives nothing, A B A an error of 2, A A B B an error of 4")

    # A B A on any slope, with weighings off by at most `eps`.
    eps, worst, lost, lost_whole = F(1, 10), F(0), F(0), F(0)
    signs = [F(k, 2) * eps for k in range(-2, 3)]
    for _ in range(400):
        level, slope = F(rng.randint(0, 100), 10), F(rng.randint(-50, 50), 10)
        cost = F(rng.randint(-10, 10), 10)
        gain = cost + F(rng.randint(-24, 24), 100)
        for errors in product(signs, repeat=3):
            y = [level + slope * i + gain * (i != 1) + e for i, e in enumerate(errors)]
            measured = (y[0] + y[2]) / 2 - y[1]
            worst = max(worst, abs(measured - gain))
            p, q = share(measured, cost, 2 * eps), F(measured >= cost)
            lost = max(lost, max(gain - cost, 0) - p * (gain - cost))
            lost_whole = max(lost_whole, max(gain - cost, 0) - q * (gain - cost))
    assert worst == 2 * eps and lost == eps and lost_whole == 2 * eps, (worst, lost, lost_whole)
    print("A B A, weighings within 0.1 t/ha: gain within 0.2, a split loses 0.1, the whole 0.2")

    # The worked example of StripTrial.md.
    y = [F(82, 10), F(85, 10), F(94, 10)]
    measured = (y[0] + y[2]) / 2 - y[1]
    assert measured == F(3, 10) and share(measured, F(1, 5), F(1, 5)) == F(3, 4)

    for call in (lambda: best_error("AXB", [0, 1, 2], 1), lambda: best_error("ABA", [0, 2, 1], 1),
                 lambda: best_error("ABA", [0, 0, 1], 1), lambda: best_error("AB", [0, 1], -1),
                 lambda: best_error("AB", [0, 1], True), lambda: best_error("", [], 1),
                 lambda: best_error("AB", [0], 1)):
        try:
            call()
        except OutOfDomain:
            continue
        raise AssertionError("input outside the hypotheses was accepted")
    print("Input outside the hypotheses is refused")


if __name__ == "__main__":
    main()
