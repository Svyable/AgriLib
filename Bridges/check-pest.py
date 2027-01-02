# SPDX-License-Identifier: 0BSD
"""Numerical control for Bridges/PestContainment.lean. Standard library only.

Follows the resistant pests day by day under random spraying plans and compares the day on which
they fill the threshold with the two closed formulas. Floating point, so a check and not a proof."""
from math import exp, log
import random


def longest(r, C, K, R0):
    return log(K / R0) / (r * (1 - K / C))


def shortest(r, C, K, R0):
    return log(K * (C - R0) / (R0 * (C - K))) / r


def below(r, C, K, R0, L):
    return log(L / R0) / (r * (1 - L / C)) + log(K * (C - L) / (L * (C - K))) / r


def filled(r, C, K, R0, plan, steps=1500):
    """Day on which the resistant pests reach K. `plan(R)` is the total while there are R of them.

    Midpoint rule in the logarithm of R, in which the rate is smooth for the plans used."""
    h = log(K / R0) / steps
    day = 0.0
    for i in range(steps):
        R = R0 * exp((i + 0.5) * h)
        day += h / (r * (1 - plan(R) / C))
    return day


def main():
    rng = random.Random(20270102)
    plans = 0
    for _ in range(150):
        C = rng.uniform(100, 5000)
        K = C * rng.uniform(0.05, 0.9)
        R0 = K * 10 ** rng.uniform(-5, -0.1)
        r = rng.uniform(0.01, 0.5)
        lo, hi = shortest(r, C, K, R0), longest(r, C, K, R0)
        assert lo < hi
        assert abs(filled(r, C, K, R0, lambda R: R) / lo - 1) < 1e-4
        assert abs(filled(r, C, K, R0, lambda R: K) / hi - 1) < 1e-9
        L = R0 * (K / R0) ** rng.random()
        mid = filled(r, C, K, R0, lambda R: max(L, R))
        assert abs(mid / below(r, C, K, R0, L) - 1) < 1e-3
        for _ in range(4):
            a, b = rng.random(), rng.uniform(0, 30)
            share = lambda R: a * (1 + (-1) ** int(b * log(R / R0) / log(K / R0))) / 2
            day = filled(r, C, K, R0, lambda R: R + share(R) * (K - R))
            assert lo * (1 - 1e-4) <= day <= hi * (1 + 1e-9)
            plans += 1
    # more room competition, more gained; almost none when the threshold is far below capacity
    assert longest(0.1, 1e9, 500, 1) / shortest(0.1, 1e9, 500, 1) < 1.0001
    hold, kill = longest(0.1, 1000, 500, 1), shortest(0.1, 1000, 500, 1)
    assert abs(hold - 20 * log(500)) < 1e-9 and abs(kill - 10 * log(999)) < 1e-9
    assert hold > 120 and kill < 70
    print(f"PASS: {plans} spraying plans in 150 fields stay between the two formulas; "
          f"example {hold:.1f} days at the threshold, {kill:.1f} when all are killed at once, "
          f"{below(0.1, 1000, 500, 1, 250):.1f} at half the threshold")


main()
