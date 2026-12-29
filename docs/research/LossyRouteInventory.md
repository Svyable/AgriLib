# Lossy route inventory and retained-stock liquidity

**Elements:** `AgriLib:lossy-route-inventory` and `AgriLib:liquidity-retained-stock`. This packet does not replace the open seed task catalogue or claim empirical transport performance.

A single divisible shipment leaves a source with opening stock \(S_s\), preserving its native opening reserve \(R_s\). The recipient first completes a pre-arrival schedule, reaching stock \(S_d\), and has a continuation requirement \(R_d\). Route retention \(\rho\) is the delivered fraction, route capacity \(C\) is measured in dispatched mass. When \(\rho>0\), the exact interval is

\[\max(0,R_d-S_d)/\rho \le x \le \min(C,S_s-R_s).\]

Pre-arrival feasibility is a separate requirement. If transit retention is zero, both local continuations must already be covered; zero shipment is then sufficient if loading capacity is nonnegative. See `dispatch_iff`, `least_dispatch`, `zero_retention_iff` in the native module. Unlike AgriLib #6's lossless network sharing and #7–8's uncertain warnings, this is one known lossy route with separate local continuation and earlier withdrawal deadlines. No network or stochastic claim.

For a specified affine freight contract paid before a nonnegative later receipt, the minimal feasible shipment also minimizes the required liquidity injection. `funded_dispatch_iff` makes this exact. The fee is charged even at zero loading in this contract; route-opening choices, loan interest, default and borrowing are outside scope. The late receipt is a separate payment, not a second sale of grain committed to the recipient's promises.

The regression uses ten source tonnes, four reserved locally, a recipient with zero stock after its first one-tonne withdrawal, three tonnes due after arrival, and half transit retention: only six tonnes can/need leave. Five tonnes of capacity cannot suffice. Even a later hundred-tonne shipment cannot cover an earlier missed withdrawal. With departure fee one, distance one, unit freight two and opening cash five, the required bridge is eight currency units even when twenty arrives later. Another checked example has terminal positive cash but fails the earlier payment.

**Verification entry point:** focused GitHub workflow for both sources, all named axiom reports and independent fresh module replay. The existence of this document is not proof of a successful verification run; inspect the exact commit's job.
