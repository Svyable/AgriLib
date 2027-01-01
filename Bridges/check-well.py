#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
"""Exact control for Bridges/SharedWell.lean: python3 -I Bridges/check-well.py

Nothing here uses the closed formulas of the bridge. The stable plan is found by solving the
first-order conditions of every farm together, its energy is added up date by date, and every farm
then tries to leave the plan. All numbers are fractions.
"""
from fractions import Fraction as F
import random


def solve(A, b):
    n = len(b)
    M = [row[:] + [c] for row, c in zip(A, b)]
    for i in range(n):
        p = next(k for k in range(i, n) if M[k][i])
        M[i], M[p] = M[p], M[i]
        M[i] = [x / M[i][i] for x in M[i]]
        for k in range(n):
            if k != i and M[k][i]:
                M[k] = [x - M[k][i] * y for x, y in zip(M[k], M[i])]
    return [row[-1] for row in M]


def energy(rest, a, q, b, days, others, own):
    """Volume times lift, date by date; density, gravity and efficiency are common factors."""
    total = F(0)
    for i, day in enumerate(days):
        drawdown = sum(a * q ** (day - days[j]) * (own[j] + others[j]) for j in range(i))
        head = rest + drawdown + a * (own[i] + others[i]) / 2 + b * own[i]
        total += own[i] * head
    return total


def stable_plan(rest, a, q, b, days, needs):
    """Solve every farm's first-order conditions at once: n volumes and one multiplier a farm."""
    n, m = len(days), len(needs)
    size = m * (n + 1)
    A, rhs = [], []
    for k in range(m):
        for i in range(n):
            row = [F(0)] * size
            for j in range(n):
                fall = a * q ** abs(days[i] - days[j])
                own = a + 2 * b if i == j else fall
                other = a / 2 if i == j else fall if j < i else F(0)
                for l in range(m):
                    row[l * (n + 1) + j] = own if l == k else other
            row[k * (n + 1) + n] = F(-1)
            A.append(row)
            rhs.append(-rest)
        row = [F(0)] * size
        for i in range(n):
            row[k * (n + 1) + i] = F(1)
        A.append(row)
        rhs.append(needs[k])
    x = solve(A, rhs)
    return [x[k * (n + 1):k * (n + 1) + n] for k in range(m)]


def others_of(plan, k):
    return [sum(c) - c[k] for c in zip(*plan)]


rng = random.Random(23)
checked = moves = negative = 0
for m in (2, 3, 4):
    for _ in range(60):
        days = sorted(rng.sample(range(12), rng.randint(2, 4)))
        a, q = F(rng.randint(1, 5)), F(rng.randint(1, 39), 40)
        edge = F(m - 1, 4) * a
        rest = F(rng.randint(0, 30))
        for b in (edge, edge + F(rng.randint(1, 9), 10), edge * F(rng.randint(0, 5), 10)):
            equal = rng.random() < 0.7
            needs = [F(10)] * m if equal else [F(rng.randint(0, 20)) for _ in range(m)]
            plan = stable_plan(rest, a, q, b, days, needs)
            for k in range(m):
                others = others_of(plan, k)
                best = energy(rest, a, q, b, days, others, plan[k])
                for _ in range(4):
                    move = [F(rng.randint(-6, 6), 3) for _ in days]
                    move[-1] -= sum(move)
                    other_plan = [x + d for x, d in zip(plan[k], move)]
                    cost = energy(rest, a, q, b, days, others, other_plan)
                    assert cost >= best and (cost > best) == any(move)
                    moves += 1
            if equal and b >= edge:
                assert all(v > 0 for row in plan for v in row)
            negative += equal and any(v < 0 for row in plan for v in row)
            checked += 1
assert negative >= 10

# The bound is sharp: just below it, enough close dates make a volume negative.
for m in (2, 3, 4):
    q, b = F(999, 1000), F(m - 1, 4) * F(9, 10)
    plan = stable_plan(F(0), F(1), q, b, list(range(8)), [F(1)] * m)
    assert min(v for row in plan for v in row) < 0
    plan = stable_plan(F(0), F(1), q, F(m - 1, 4), list(range(8)), [F(1)] * m)
    assert min(v for row in plan for v in row) > 0

# A farm alone never wants to put water back, with or without friction.
for q in (F(1, 10), F(3, 4), F(999, 1000)):
    assert min(stable_plan(F(5), F(1), q, F(0), [0, 1, 2, 5], [F(1)])[0]) > 0

# The worked examples.
q = F(3, 4)
assert stable_plan(F(7), F(1), q, F(0), [0, 1, 2], [F(1100)] * 2) == [[800, -100, 400]] * 2
assert stable_plan(F(7), F(1), q, F(1, 4), [0, 1, 2], [F(1500)] * 2) == [[848, 284, 368]] * 2
print(f"{checked} plans, {moves} ways to leave them, {negative} plans with a negative volume: ok")
