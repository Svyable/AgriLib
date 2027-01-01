# 100 arithmetic-tensor-inspired AgriLib transfer proposals

**100 proposed; 0 verified.** This is a planning ledger, not 100 new theorems or a claim of agricultural performance. Native AgriLib revision [a59d521e](https://github.com/Svyable/AgriLib/tree/a59d521eb3cd43d3bcb83399ee1758bb0ac3078b); primary donor series [OpenAI guide](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/guide/guide.tex) at [c2ab1aac](https://github.com/openai/math/tree/c2ab1aacf3956511db957253dc2a81f987ce529a). Read the guide and all 39 paper abstracts. The proposed mechanisms are original finite analogies in our application domain, not reproductions of the donor conjectural/analytic results. No donor source is used as an axiom or copied into Lean.

The machine-readable [ledger](./agri-arithmetic-tensor-transfer-100.json) records 100 stable IDs, hypotheses, a sharp counterexample/control, exact native declaration/file/blob anchors and distinct proposed agricultural client. It lists all 39 source abstracts with immutable paths and blobs. Existing consumer pages are anchors, not implementations of these new proposals.

## Review gates

* Recheck statement/hypothesis/declaration overlap against current main, active PRs [#7](https://github.com/Svyable/AgriLib/pull/7) and [#8](https://github.com/Svyable/AgriLib/pull/8), native original MOL-A and sibling library cohorts. No warning-design or bandwidth optimum is being replaced here.
* Prefer the existing generic Mathlib/MEL/EnergyLib/WaveLib proof and a distinct AgriLib client. Shared declarations count once; if the exact same endpoint is already valid, mark reuse or retire instead of proving twice. A proposal is not a discovery, release, or research priority claim.
* After actual matching proof, use warning-fatal direct build, named standard-only axioms, fresh independent kernel replay and exact-head CI. Confirm a sharp negative control; distinguish empirical calibration/units from mathematical assumptions.

## First ten for theorem review

### ATC-A001 — Minimum identifying stock measurements

- Statement and hypotheses: For finite real observations Mx and nutrient row a, a·x is determined on all x iff a annihilates ker M; equivalently a lies in row span over ℝ. If operating domain has interior, difference vectors can be scaled into it.
- Native anchor: [`Adequate`](https://github.com/Svyable/AgriLib/blob/a59d521eb3cd43d3bcb83399ee1758bb0ac3078b/AgriLib/Nutrition.lean); inspiration: [Paper XI](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XI/paper.tex).
- Proof obligation: Use finite matrix linear maps over ℝ and the row-space/kernel annihilator theorem. State exact forward by x−y; reverse take x=v,y=0; prove interior box witness via positive finite minimum margin/scale. Use unweighted 2-stock example; no statistical conclusion.
- Falsifier: M=(1,1), a=(1,0): (1,0),(0,1) share report.

### ATC-A008 — Finite moments identify a small yield histogram

- Statement and hypotheses: On n distinct known yields, first n power sums k=0…n−1 of finite masses uniquely determine all masses via invertible Vandermonde. Show first n−1 insufficient for n≥2 when an interior normalized mass vector exists.
- Native anchor: [`meanReturn`](https://github.com/Svyable/AgriLib/blob/a59d521eb3cd43d3bcb83399ee1758bb0ac3078b/AgriLib/Risk.lean); inspiration: [Paper XX](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XX/paper.tex).
- Proof obligation: For distinct support t_i and p,q: if Σ_i p_i t_i^k=Σ_i q_i t_i^k for all k<n, use Lagrange polynomial L_j(t_i)=δᵢⱼ of degree<n to sum and deduce p_j=q_j. For n≥2, rank-nullity supplies nonzero kernel of first n−1 moment rows; constant row gives mass zero. Interior probability vector plus sufficiently small signed perturbation produces two distinct valid laws.
- Falsifier: Support 0,1,2 with equal first moment but different masses.

### ATC-A013 — Volume-weighted soil-core dispersion identity

- Statement and hypotheses: For core volumes v_i>0 and densities d_i=m_i/v_i, pooled density equals volume-weighted mean; Σ v_i(d_i−d̄)²=(1/Σv)Σ_{i<j}v_iv_j(d_i−d_j)².
- Native anchor: [`bulkDensity`](https://github.com/Svyable/AgriLib/blob/a59d521eb3cd43d3bcb83399ee1758bb0ac3078b/AgriLib/SoilCrops.lean); inspiration: [Paper XIV](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XIV/paper.tex).
- Proof obligation: For nonempty finite cores v_i>0, V=Σv_i, d_i=m_i/v_i. Prove Σv_i d_i=Σm_i and weighted identity 2V Σv_i(d_i−d̄)^2=Σ_i,j v_i v_j(d_i−d_j)^2 by expansion. Zero iff all densities equal. Negative/zero weights outside physical formula.
- Falsifier: Equal-volume mean incorrect for volumes1,3 densities1,3.

### ATC-A015 — Two-way balanced farmland variance

- Statement and hypotheses: For complete rectangular table x_ij with uniform weights, double-center interaction r=x−rowmean−colmean+grandmean orthogonal to row and column components; exact sum squares split.
- Native anchor: [`returnVariance`](https://github.com/Svyable/AgriLib/blob/a59d521eb3cd43d3bcb83399ee1758bb0ac3078b/AgriLib/Risk.lean); inspiration: [Paper XVIII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XVIII/paper.tex).
- Proof obligation: On finite nonempty rows and columns, define grand, row, column means and centered components. Show sums of each centered component and row/column interaction marginals zero. Expand cross terms, exact norm² split with multiplicities #rows/#cols. 2×2 checkerboard has pure interaction, constant table pure grand.
- Falsifier: Missing a cell invalidates uniform rectangular identity.

### ATC-A023 — Sparse primal witnesses for added nutrient availability

- Statement and hypotheses: Given finite candidate nonnegative additions z and m-dimensional effective nutrient constraint A z≥d, any feasible conic representation can be reduced along dependence to at most m+1 nonzero additions preserving nutrient and total cost.
- Native anchor: [`repair_cost_certificate`](https://github.com/Svyable/AgriLib/blob/a59d521eb3cd43d3bcb83399ee1758bb0ac3078b/AgriLib/Nutrition.lean); inspiration: [Paper XVI](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XVI/paper.tex).
- Proof obligation: Let columns z_i=(A_i,c_i)∈ℝ^(m+1), coefficients λ≥0. Among representations of the same joint nutrient/cost vector choose support minimal (finite subsets). If support>m+1, get nonzero linear dependence supported there, orient coefficient positive and subtract min_{h_i>0}λ_i/h_i times dependence. Nonnegativity preserved, support strictly smaller. No optimizer existence assumed.
- Falsifier: Without preserving cost, same nutrients may hide expensive substitute.

### ATC-A033 — Tree route unique signed transfer

- Statement and hypotheses: For signed flows on finite rooted tree, specified net receipts with zero total determine unique edge values equal to subtree sums. No capacities/nonnegative direction implied.
- Native anchor: [`receipt`](https://github.com/Svyable/AgriLib/blob/a59d521eb3cd43d3bcb83399ee1758bb0ac3078b/AgriLib/Sharing.lean); inspiration: [Paper X.A](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/X.A/paper.tex).
- Proof obligation: Finite rooted tree with real signed flows and target b summing0. Direct edge child→parent; assign flow on edge equal negative sum of desired receipts on child subtree. Summing conservation proves receipt b; leaf/subtree cut proves uniqueness. Explicit orientation and tree hypothesis; triangle circulation counterexample. Consume shared graph API if available.
- Falsifier: Cycle permits arbitrary circulation and destroys uniqueness.

### ATC-A049 — Gram determinant identifies perfect correlation

- Statement and hypotheses: Weighted centered covariance matrix of two outcomes has nonnegative determinant; under positive support and both variances positive, zero iff proportional centered outcomes on support. Sign of proportionality recorded.
- Native anchor: [`returnCovariance`](https://github.com/Svyable/AgriLib/blob/a59d521eb3cd43d3bcb83399ee1758bb0ac3078b/AgriLib/Risk.lean); inspiration: [Paper XV.A](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XV.A/paper.tex).
- Proof obligation: With normalized nonnegative weights and positive variances, define centered x,y, b=Cov/Var x. Exact weighted residual Σw(y−bx)^2=Var y−Cov²/Var x. Thus Gram determinant ≥0, equality iff y=bx on every positive weight state. Include zero-weight residual exception and negative perfect correlation witness.
- Falsifier: Outcomes x=(−1,1),y=(1,−1) perfect negatively correlated.

### ATC-A053 — Cost-share inner product residual certificate

- Statement and hypotheses: If positive weights set proportional shares s_i=Bw_i/Σw, then for any alternative t with same total, Σ(t_i−s_i)^2/w_i equals Σt_i²/w_i−B²/Σw, unique minimum.
- Native anchor: [`proportionalCostShare`](https://github.com/Svyable/AgriLib/blob/a59d521eb3cd43d3bcb83399ee1758bb0ac3078b/AgriLib/Cooperative.lean); inspiration: [Paper XIV](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XIV/paper.tex).
- Proof obligation: For finite nonempty positive weights w and B≥0, let W=Σw, s_i=Bw_i/W. Expand Σ(t_i−s_i)^2/w_i; cross term is 2BΣt_i/W=2B²/W when Σt=B. Equality iff each t=s; native proportional share is feasible nonnegative. Nonpositive weights excluded.
- Falsifier: Zero weight requires zero-share restriction; division otherwise undefined conceptually.

### ATC-A087 — Joint two-point law from marginals and mixed moment

- Statement and hypotheses: For binary indicators X,Y, values m_X,m_Y and q=E(XY) determine all four masses q,m_X−q,m_Y−q,1−m_X−m_Y+q with exact positivity interval max(0,m_X+m_Y−1)≤q≤min(m_X,m_Y).
- Native anchor: [`meanReturn`](https://github.com/Svyable/AgriLib/blob/a59d521eb3cd43d3bcb83399ee1758bb0ac3078b/AgriLib/Risk.lean); inspiration: [Paper XX](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XX/paper.tex).
- Proof obligation: On four binary joint masses p00,p01,p10,p11, total1, mX=p10+p11,mY=p01+p11,q=p11. Solve linearly; positivity iff q in stated Fréchet interval. Construct all feasible q explicitly on Fin2×Fin2. Show extreme dependence with equal marginals and no causal conclusion.
- Falsifier: Marginals half alone allow joint 0 or1/2.

### ATC-A093 — Common calibrated fertilizer decision across target menu

- Statement and hypotheses: Given positive p,k and finite menu of target levels 0≤y<p, threshold T(y)=ky/(p−y) strictly increases. Bounded closed fertilizer interval [l,u] yields a target decision vector fixed for all f in interval iff no threshold lies in (l,u]; endpoint tie is success. Construct two endpoint differing decisions if any threshold crossed.
- Native anchor: [`fertilizer_threshold`](https://github.com/Svyable/AgriLib/blob/a59d521eb3cd43d3bcb83399ee1758bb0ac3078b/AgriLib/YieldResponse.lean); inspiration: [Paper VII.B](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/VII.B/paper.tex).
- Proof obligation: For p,k>0 and finite targets y∈[0,p), native fertilizer threshold gives decision iff T(y)≤f for f≥0. For closed 0≤l≤u, invariance iff no T in (l,u]; if violated l fails and u succeeds. Strictly increasing thresholds follow cross multiplication. Single-target threshold is prior native, not a second credit.
- Falsifier: l=T(y) gives all meet; replacing (l,u] by [l,u] falsely reports ambiguity.

## All 100 distinct proposed targets


### identification

- ATC-A001: Minimum identifying stock measurements ([XI](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XI/paper.tex)).
- ATC-A002: Calibration-preserving soil cores ([VII.B](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/VII.B/paper.tex)).
- ATC-A003: Two calibrated balances identify seepage and evaporation separately ([V](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/V/paper.tex)).
- ATC-A004: Compatible yield sensors on shared support ([VI](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/VI/paper.tex)).
- ATC-A005: Dimension of unobservable resource exchanges ([XII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XII/paper.tex)).
- ATC-A006: Equivalent report alphabets up to relabeling ([X](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/X/paper.tex)).
- ATC-A007: Factorized farm cash observations ([XV](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XV/paper.tex)).
- ATC-A008: Finite moments identify a small yield histogram ([XX](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XX/paper.tex)).
- ATC-A009: Two-step sufficient nutrient test ([XXIV](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XXIV/paper.tex)).
- ATC-A010: Exact consistency of multiple assay systems ([XXIX](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XXIX/paper.tex)).

### quadratic pairing

- ATC-A011: Within-and-between yield variance ([II](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/II/paper.tex)).
- ATC-A012: Orthogonal projection of paired crop shocks ([XVIII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XVIII/paper.tex)).
- ATC-A013: Volume-weighted soil-core dispersion identity ([XIV](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XIV/paper.tex)).
- ATC-A014: Signed delivery error orthogonal split ([II](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/II/paper.tex)).
- ATC-A015: Two-way balanced farmland variance ([XVIII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XVIII/paper.tex)).
- ATC-A016: Weighted nutrient distance to equal-coverage line ([XIV](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XIV/paper.tex)).
- ATC-A017: Incremental explained variance of orthogonal assays ([XVIII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XVIII/paper.tex)).
- ATC-A018: Weighted soil-stratum orthogonal contrast ([II](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/II/paper.tex)).
- ATC-A019: Orthogonal present-value stress factors ([XIV](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XIV/paper.tex)).
- ATC-A020: Projection rank lowers residual under nested signal spaces ([XVIII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XVIII/paper.tex)).

### constraint support

- ATC-A021: Redundant nutrient constraints certificate ([XIII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XIII/paper.tex)).
- ATC-A022: Relaxing a pump constraint with active-set certificate ([XIII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XIII/paper.tex)).
- ATC-A023: Sparse primal witnesses for added nutrient availability ([XVI](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XVI/paper.tex)).
- ATC-A024: Minimal assay support for removal target ([XVI.A](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XVI.A/paper.tex)).
- ATC-A025: Information quotient under binding targets ([XII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XII/paper.tex)).
- ATC-A026: Invisible offset cycles from paired balance records ([XI](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XI/paper.tex)).
- ATC-A027: Independent finite cut constraints ([X.A](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/X.A/paper.tex)).
- ATC-A028: Finite prime-like modality restrictions ([XVI.B](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XVI.B/paper.tex)).
- ATC-A029: Reduced independent test basis ([XXVI](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XXVI/paper.tex)).
- ATC-A030: Feasible finite resource exchanges on a face ([XVI.C](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XVI.C/paper.tex)).

### route topology

- ATC-A031: Closed route multiplier and traversal invariance ([III](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/III/paper.tex)).
- ATC-A032: Potential-free path cost iff cycle sums vanish ([IX](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/IX/paper.tex)).
- ATC-A033: Tree route unique signed transfer ([X.A](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/X.A/paper.tex)).
- ATC-A034: Cycle circulation raises gross haul without net delivery ([IV](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/IV/paper.tex)).
- ATC-A035: Coarse partition of signed hub balances ([X](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/X/paper.tex)).
- ATC-A036: Transport bill invariant under lossless subdivision ([VIII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/VIII/paper.tex)).
- ATC-A037: Periodic storage fixed stock and phase sensitivity ([III](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/III/paper.tex)).
- ATC-A038: Reservoir balance cochain exactness ([IX](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/IX/paper.tex)).
- ATC-A039: Reachability classes and pooled grain transfer ([XVII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XVII/paper.tex)).
- ATC-A040: Boundary-only stock invariant across internal routing ([XXVIII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XXVIII/paper.tex)).

### coordinate algebra

- ATC-A041: Two-resource inverse and determinant sign ([IV](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/IV/paper.tex)).
- ATC-A042: Separable field allocation rank reduction ([VII.A](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/VII.A/paper.tex)).
- ATC-A043: Two rotations indistinguishable by mean but not moments ([IV](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/IV/paper.tex)).
- ATC-A044: Sharp core density error under two interval calibrations ([V](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/V/paper.tex)).
- ATC-A045: Exact serial interest product comparison ([XV](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XV/paper.tex)).
- ATC-A046: Signed cashflow present-value cancellation roots ([XV.B](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XV.B/paper.tex)).
- ATC-A047: Calibration common-mode preservation ([VII.B](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/VII.B/paper.tex)).
- ATC-A048: Ordered pivot identification of scarce production ([VII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/VII/paper.tex)).
- ATC-A049: Gram determinant identifies perfect correlation ([XV.A](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XV.A/paper.tex)).
- ATC-A050: Equivalent price bases preserve all feasible revenue ([XXIX](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XXIX/paper.tex)).

### signed balance

- ATC-A051: Positive-negative margin cancellation decomposition ([XV.A](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XV.A/paper.tex)).
- ATC-A052: Signed flux bound under common unknown bias ([IX](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/IX/paper.tex)).
- ATC-A053: Cost-share inner product residual certificate ([XIV](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XIV/paper.tex)).
- ATC-A054: Orientation reversal of signed route ledger ([XV.B](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XV.B/paper.tex)).
- ATC-A055: Nested interval cashflow inclusion-exclusion ([XVI.D](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XVI.D/paper.tex)).
- ATC-A056: Signed shadow coefficients across lower and upper nutrient tests ([XIII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XIII/paper.tex)).
- ATC-A057: Finite block transport lowers local shortage exactly ([XIX](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XIX/paper.tex)).
- ATC-A058: Instrument disagreement localizes a balance jump ([III](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/III/paper.tex)).
- ATC-A059: Gross crop shock energy versus net cancellation ([XVIII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XVIII/paper.tex)).
- ATC-A060: Exact scale-normalized cash comparison ([XXIX](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XXIX/paper.tex)).

### symmetry

- ATC-A061: Permutation covariance of member budgets ([VIII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/VIII/paper.tex)).
- ATC-A062: Group-orbit averaging preserves land feasibility ([X](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/X/paper.tex)).
- ATC-A063: Exchange allocation with pairwise convex cost certificate ([XXII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XXII/paper.tex)).
- ATC-A064: Symmetry of matched crop allocations ([XXIII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XXIII/paper.tex)).
- ATC-A065: Cheapest matching of shipped loads to tariffs ([VIII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/VIII/paper.tex)).
- ATC-A066: Cyclic rotation exposure with time-varying yields ([XVII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XVII/paper.tex)).
- ATC-A067: Symmetry-projected delivery improves L1 deviation ([XXI](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XXI/paper.tex)).
- ATC-A068: Household type aggregation sufficiency ([XXIV](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XXIV/paper.tex)).
- ATC-A069: Coordinate price symmetry and equal exposure ([XXIII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XXIII/paper.tex)).
- ATC-A070: Unit-change covariance of irrigation energy ([XXIX](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XXIX/paper.tex)).

### integer arithmetic

- ATC-A071: Integer packet ceiling and seed surplus ([V](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/V/paper.tex)).
- ATC-A072: Integral batch split overhead ([XXV](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XXV/paper.tex)).
- ATC-A073: Divisible servings and synchronized batch counts ([VII.A](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/VII.A/paper.tex)).
- ATC-A074: Integer inventory under integral lossless schedule ([XXVI](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XXVI/paper.tex)).
- ATC-A075: Residue obstruction to exact fortified batch target ([XXVIII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XXVIII/paper.tex)).
- ATC-A076: Exact rational germination count compatibility ([XXV](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XXV/paper.tex)).
- ATC-A077: Least simultaneous trip threshold with cargo groups ([XVI.A](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XVI.A/paper.tex)).
- ATC-A078: Exact smallest monetary unit under rational rate ([VII.B](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/VII.B/paper.tex)).
- ATC-A079: Lattice crop rotation grid coarsening ([XXVII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XXVII/paper.tex)).
- ATC-A080: Integral cash ledger balance parity ([XXVI.A](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XXVI.A/paper.tex)).

### finite products

- ATC-A081: Product finite scenario expectation factorization ([I](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.tex)).
- ATC-A082: Kronecker resource separability ([VII.A](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/VII.A/paper.tex)).
- ATC-A083: Product recipe and household scaling covariance ([VI](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/VI/paper.tex)).
- ATC-A084: Independent multiplicative crop-grade variance ([XVI.C](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XVI.C/paper.tex)).
- ATC-A085: Two-dimensional simultaneous route retention ([I](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.tex)).
- ATC-A086: Independent report product alphabet cardinality ([XVII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XVII/paper.tex)).
- ATC-A087: Joint two-point law from marginals and mixed moment ([XX](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XX/paper.tex)).
- ATC-A088: Cartesian robust menu reduction across independent resource blocks ([XXIII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XXIII/paper.tex)).
- ATC-A089: Marginal covariance under additive independent components ([XVI.D](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XVI.D/paper.tex)).
- ATC-A090: Tensor product of proportional district and time shares ([VIII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/VIII/paper.tex)).

### ordered certificates

- ATC-A091: Lexicographic tie breaking for report plans ([XXVII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XXVII/paper.tex)).
- ATC-A092: Finite diagnostic testing of piecewise-affine tariff ([XXI](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XXI/paper.tex)).
- ATC-A093: Common calibrated fertilizer decision across target menu ([VII.B](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/VII.B/paper.tex)).
- ATC-A094: Finite witness sufficiency for worst allocation error ([XXIV](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XXIV/paper.tex)).
- ATC-A095: Stable report classification under exact order embedding ([XXIX](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XXIX/paper.tex)).
- ATC-A096: Sparse certificate support for overlapping drought intervals ([XVI](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XVI/paper.tex)).
- ATC-A097: Integer max-shortfall optimum by threshold feasibility ([XXII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XXII/paper.tex)).
- ATC-A098: Ranking structural nutrient bottleneck independently of units ([XXVII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XXVII/paper.tex)).
- ATC-A099: Finite strict margin stability of selected report plan ([XXVIII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XXVIII/paper.tex)).
- ATC-A100: Exact equality of prefix ledgers from all threshold tests ([XXIX](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XXIX/paper.tex)).

## Pinned source reading inventory

- [Paper III](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/III/paper.tex), blob `00116dc365da77bdb8b3a66cfd0c850bcfe7c51c`: Local returns and discrete residual jumps.
- [Paper IV](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/IV/paper.tex), blob `9f1979ac69181b0b074c399fba1884bea78de129`: Spectral and determinant witnesses.
- [Paper I](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/I/paper.tex), blob `1b4361951840c2bd1d159df1d93dffa85345a864`: Independent-coordinate tensor operations and finite product accounting.
- [Paper V](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/V/paper.tex), blob `448144d83c9e23add1bd30d57925782153b9be6d`: Exact integral restrictions and calibrated operators.
- [Paper VI](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/VI/paper.tex), blob `94b4e0d8845b93598d76b9b774f567e139c6dec5`: Compatible realizations and matched local data.
- [Paper II](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/II/paper.tex), blob `475eff01c98c482f7e3795aba1fc403ea56bba99`: Positive pairings and orthogonal decompositions.
- [Paper X](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/X/paper.tex), blob `bcbc3f9c1d352ce3648f755d431e5f3f68af2467`: Equivalence of labeled realizations.
- [Paper X.A](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/X.A/paper.tex), blob `800368a5b70e2d068b19c5cd88bb6f88bc813589`: Local consistency versus global lift.
- [Paper IX](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/IX/paper.tex), blob `34d3b7fd07b76dc99c2912c2657f060d11c41294`: Local residues, connections and signed constraints.
- [Paper XI](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XI/paper.tex), blob `9fc0bf139d9809d56e0dcb9d1488342548883c25`: Detecting independent classes through affine differences.
- [Paper VII.B](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/VII.B/paper.tex), blob `4dde236342422f5c112d537c18bc63baac5ed46a`: Specialization preserving previous relations.
- [Paper VII.A](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/VII.A/paper.tex), blob `a7cbfc0112d0708d882d78c09e6e41502da955aa`: Disjoint measurement products and lattice modifications.
- [Paper VIII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/VIII/paper.tex), blob `f403de0b671500cff4f2b6994497a3266dda8b63`: Structure-preserving transfer and functorial operations.
- [Paper XVI.A](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XVI.A/paper.tex), blob `cb9cda4115cfce7964679d31911dffbcc7ee121f`: Least supporting certificate degree.
- [Paper VII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/VII/paper.tex), blob `27c8e97a09d198a0f6e877bd590ff0ece7bbee5a`: Spectral constraints extracted from operator data.
- [Paper XII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XII/paper.tex), blob `6200c7ab67a04d22ac24f9e4ed37f25496c71558`: Dimensions of independent solutions modulo invisible directions.
- [Paper XIV](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XIV/paper.tex), blob `c66c2618bfba02eae85ccf165ae5ef4fefb14ef9`: Pairings and quadratic measurements.
- [Paper XV.B](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XV.B/paper.tex), blob `53c55ed81306b9174bd94e2d9281eb4e8dfa57db`: Common bases for signed measurements.
- [Paper XV](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XV/paper.tex), blob `90df6438120a5afdbd4081dfe6a32b36a79494e7`: Determinant factorization and global volumes.
- [Paper XVI.B](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XVI.B/paper.tex), blob `972c3cec467f9a3ae44893987a1a55f39b1b94b5`: One simultaneous realization and local compatibility.
- [Paper XIII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XIII/paper.tex), blob `d2cd8e680751f245148137c189276296a502e2fa`: Relaxing conditions at specified locations.
- [Paper XIX](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XIX/paper.tex), blob `79e176ed5d4d911eb57e7c20e6d8ec3bebaa5592`: Transfer preserving local boundary information.
- [Paper XV.A](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XV.A/paper.tex), blob `77971808d581b4363010e11838417be73be429d9`: Signed evaluations and orientations.
- [Paper XXII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XXII/paper.tex), blob `60ba707021b2937e8145aa1649dfd83f602c4799`: Realization under symmetry-compatible constraints.
- [Paper XVI.D](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XVI.D/paper.tex), blob `e789b348585e4b704fd0596875b3641922c9ee8b`: Composition of mixed extensions.
- [Paper XVIII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XVIII/paper.tex), blob `8c626d50e016679eb5540eca6f50fe12193a6530`: Orthogonal components and energy accounting.
- [Paper XX](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XX/paper.tex), blob `f550239b539cb34215221990f77a8863a050b33b`: Recovering spectral data from one count.
- [Paper XVI.C](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XVI.C/paper.tex), blob `897fefbf6fda08e00c9b7f0238fab1e9268eeeaf`: Tensor inclusion and realization of product classes.
- [Paper XVI](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XVI/paper.tex), blob `37874ad0759803331505f7ddc7673e9446653d66`: Supporting subobjects and sparse representatives.
- [Paper XXI](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XXI/paper.tex), blob `6c087853c9b6e5b4ea8f3a2b7d615e48eb521dce`: Local tests for global properties.
- [Paper XXIV](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XXIV/paper.tex), blob `05d2fbd32527fe286f9349fa90a3dc42fd4141cf`: Reducing an assertion to sufficient tests.
- [Paper XXVII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XXVII/paper.tex), blob `8dc5be5625202e7b160f241f8810b869a0999573`: Ordered spectral refinements and independent coordinates.
- [Paper XVII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XVII/paper.tex), blob `6d8f56882ae74f4d1e74d156beb717202fb5c1f3`: Characterization by smaller generating objects.
- [Paper XXIII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XXIII/paper.tex), blob `146e738f98986e523cd67ee6364113e01301fcfd`: Transfer and weighted multiplicity.
- [Paper XXIX](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XXIX/paper.tex), blob `95b6aaea7ba9958efe2ca483823c6eac683bb30f`: Agreement across comparison systems and invariants.
- [Paper XXV](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XXV/paper.tex), blob `bd48cc97ef8c3f2f3fc1b8bbd4fef2b5eff15edc`: Integral packets and lifting obstructions.
- [Paper XXVIII](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XXVIII/paper.tex), blob `0cfb2d80dcb3dbe025e6e3b6594aca46ddd19160`: Forgetting interior data and retaining boundary maps.
- [Paper XXVI.A](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XXVI.A/paper.tex), blob `ba2b24c9e2edd4806395abec521cb79b50dea08f`: Integral weights in exceptional cases.
- [Paper XXVI](https://github.com/openai/math/blob/c2ab1aacf3956511db957253dc2a81f987ce529a/preprints/The-arithmetic-tensor-curve-December-30-2026/XXVI/paper.tex), blob `a544e1d297458ecdd759c8e02bd750e41f5c199c`: Integral cochains and shared eigenspace data.
