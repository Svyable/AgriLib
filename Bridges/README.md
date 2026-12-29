# Cooperative grain transport

The farms share once after current storage losses and harvest, while settling today's deliveries. Flows are divisible, lossless and can relay through other farms. Storage limits apply at boundaries. Each farm then runs its own finite schedule with controlled surplus removal. Retention in future rows must be positive, and physical examples use at most 100%. The model excludes later transfers, vehicle indivisibility, congestion, storage charges and terminal salvage.

Write dᵢ for A013's future opening reserve minus the current balance at farm i. Negative need is exportable grain. First check room at each farm, including all future suffixes. A failure there cannot be repaired by shipping once. Then for every subset S sum the needs and subtract the capacities of directed roads entering S.

* `sharing_iff` in namespace AgriLib.Cooperative.Sharing tests whether all these deficits are nonpositive. Check the whole network as well as smaller groups.
* least_external gives the maximum deficit, including zero from the empty group, as the least total replacement grain. Purchases are possible at all farms.
* For a road plan L + tW with nonnegative L and W, a positive deficit with zero added incoming capacity blocks every scale. Otherwise least_transport gives the maximum positive ratio of deficit to added incoming capacity. A single proposed road with unit coefficient measures its required capacity in tonnes.
* ConnectionValue.lean allows different local purchase prices and linear freight rates. It proves attainment, monotonicity and the largest connection fee relative to isolation. Costs in this application are nonnegative. With uniform unit price and free transport one worst deficit prices all emergency purchases. Otherwise the least-cost plan can buy more tonnes than the physical minimum.

In SharingExample.lean, the sender has five spare tonnes. The receiver has two now but needs six to cover a future three-tonne delivery with half retention. The road must carry at least four tonnes. At $10/t replacement and $3/t freight its value is $7 times the lesser of capacity and four. Cutting the receiver's store to five makes every receipt fail.

Run the optional check from the AgriLib root with Svyable/matheconlib at be6aed147eeeaeef264c4805275f0115e3586110. The source blob is checked separately. This reuses the existing AidEntry directed routing theorem without a core dependency.

    lake --wfail build AgriLibTest.Sharing
    lake env bash Bridges/check-sharing.sh /path/to/matheconlib

See .github/workflows/sharing.yml for dependency cache setup. AgriLib and the adapter use 0BSD. The imported MathEconLib source remains under its own Apache 2.0 terms. OpenAI Codex assisted with the proofs, examples and checks.

## Moving grain across dates

SpaceTime.lean prices finite dated networks. Use one vertex per site and
date, splitting lots into separate vertices when they cannot be mixed.
Enter arcs only for physically available movements. A storage arc moves
grain forward in time. Same-day transshipment is allowed. For a shared
silo, set the resource load to one on all carry arcs entering that
storage interval and zero elsewhere. Add a row per road or truck as needed.
For multi-day occupancy include every occupied interval. Capacity and
freight apply to dispatched tonnes. Arrival gets only the retained share.

The isolated benchmark serves min(grain, order) locally at each date.
Remaining orders are replaced at local unit prices. Replacement grain
cannot be forwarded. All units are divisible, costs are linear, grain can
be discarded freely, and dates and yields are known. There are no fixed
charges, integer trucks or credit constraints.

* balance expands each matrix row into dispatch less usable arrivals.
* isolated proves the best attainable benchmark when every arc is disabled.
* exact_value gives an optimal flow and equal least price bill via the
  pinned MathEconLib FiniteLP.strong. The bill prices initial grain, order
  limits and resource capacity. Subtract the isolated gain to get savings.
* upgrade caps the value of extra space using an old optimal price.
  Reprice after a bottleneck changes.
* Silo.lean independently solves a two-lot instance directly from its
  six physical decisions. Its upper and attain proofs give $12/t up to
  four tonnes, $6/t through ten, then zero. Charging $7/t for all six
  tonnes earns a net $18, while renting four earns $20.

The same check-sharing.sh command audits and replays both modules and
the pinned Farkas and FiniteLP donors. No dependency or lock changes.

## Advance warnings (#18)

Advance.Policy ties gross dispatch on each arc across scenarios with the
same observed history at dispatch. Use a common site-date and arc calendar.
For a failed road set its dedicated resource capacity to zero. If it fails
after loading, use zero retention instead. Change grain for uncertain harvests.
Use only histories available at that decision, including earlier observations.
Service is full recourse, so schedule service after revelation or model earlier
commitments with tied delivery arcs. Feasibility applies even at weight zero.
Use nonnegative weights summing to one for expected dollars.

Advance.exact_warning attains both optima for any refinement. The difference
in gains equals the reduction in replacement and routing costs since the
all-replacement bill cancels. The dual adds unrestricted prices on dispatch
equalities with zero RHS. Advance.premium characterizes zero value by a
common optimizer. FiniteLP.strong_mixed is the pinned MathEconLib donor.

RoadAlert independently solves a two-message example. Stage up to D before
road status and harvest are known. A full harvest needs no help. Otherwise
cover D minus staged tonnes by late shipment if open or local purchase if
closed. Enter joint masses, not conditional probabilities, in score. Dispatch
D exactly for positive scores (choose zero on ties). A warning improves the
bill exactly when the two scores have opposite strict signs for D positive.
The default example saves $10.50. Different positive scores alone save zero.

## Warning × capacity (#22)

Interaction.bracket applies directly to Advance.Policy with arbitrary
finite scenarios and dated lossy networks. Compute optimal prices before
and after each expansion under each history system. Multiply each price
vector by the changed RHS. A positive lower bound certifies complements,
a negative upper bound certifies substitutes. Overlapping bounds may be
inconclusive. Interaction.exists_cert supplies each endpoint certificate.
Keep market data fixed and change only resource rows, including shared
storage or road capacity. The result needs no smoothness or unique prices.

Stage is a separate direct solution for a two-path network. A shortage D
occurs with probability q. Otherwise demand is zero. Early tonnes x
traverse a road and storage in series (effective cap S). Backup tonnes y
use a late road after demand is known (cap R). Both caps are clipped at D.
An emergency supplier covers the residual. All costs are per tonne with
0 ≤ early e ≤ late l ≤ emergency p. No resale or loss. A perfect warning
eliminates wasted good-state dispatch. Set a=q(p-e), b=q(p-l), c=qp-e.
The two linear objectives follow from account and blind. Sending excess
cannot improve either bill. The routing theorems work directly on x,y.

When c ≤ b the warning premium is (a-b)S + (b-max(0,c)) min(S,D-R).
When c ≥ b it is (a-c)S. Only the backup path can substitute here.
The same cap R can represent a backup store releasing grain after demand
is observed. The distinction is timing and the path served. At q=1/2,
p=16, e=6, l=8, D=10, S=4 and R=6 the premium is $12.
Increasing S by two adds $2 to the premium. Increasing R instead removes
$4. These interactions are changes in gross benefits before upgrade fees.
