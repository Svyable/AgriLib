# Physical value of warning bandwidth

Use [Bandwidth Desk](../docs/BandwidthDesk.html) offline. Select Unequal losses.
At two messages, splitting 6,2,2,2 tonnes into two pairs costs at least eight
tonnes. Isolating the six-tonne district and grouping the other three costs
six. No policy can use less because one district needs six on its own.

For finite scenarios and outputs, pick an encoder. Each received output
requires the componentwise maximum opening reserve of its compatible schedules,
or zero for an unused output. Discard encoders violating a loading constraint
at any output. B*(k) is the minimum over the remaining encoders of the largest
output total. An empty candidate set represents infeasibility. Theorems
design_iff and curve_iff give both directions, including attainment, for
nonnegative budgets and downward-closed constraints accepting zero.
For a physical channel give each input at least one possible output.
The formal relation also permits silent inputs with no obligation. Model
lost messages by an explicit output, never by deleting their scenarios.

For reliable fixed-length words, finite_iff checks each scenario in isolation.
When feasible, symbols finds the smallest positive label count and bits_iff
gives the exact ceiling base-two logarithm. Arbitrary noisy channel families
need not improve monotonically with alphabet size. No noisy coding rate is claimed.

Run bash Bridges/bandwidth.sh from the repository root. The bridge verifies
the pinned native source hashes and reduces only the Mathlib import surface.
The battery holds r > 0 kWh per tonne throughout a fixed net schedule.
Let D be the net schedule’s prefix range including time zero. For stock S,
fleet limit F and battery capacity C, powered_iff gives the joint limit
q = min(S, F, (C − D)/r). In the three-district example, powered_three
gives the minimum reliable bits as 0 at q ≥ 6, 1 at 4 ≤ q < 6 and 2
at 2 ≤ q < 4. No fixed word suffices below 2. For S = F = 6, D = 3
and r = 2, the battery thresholds are 7, 11 and 15 kWh.
Initial charge may vary by message. The desk uses a single affected district
and integer opening loads, shared fleet capacity and optional common erasure.
It enumerates unlabeled partitions. The browser test compares against labeled
assignments. JavaScript is tested separately from Lean.
