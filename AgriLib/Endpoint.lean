-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.OddsExample
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-!
# Exact terminal calibration alone gives no approximation factor

The first alarm is followed by an irreversible insurance decision.
The settlement signal is the same bit with opposite coding. Its only
possible answer after a is !a, so the full history has exactly the
same Bayesian posterior as the first cell. Both settlement leaves
deliver the already chosen payoff.
-/
@[expose] public noncomputable section
namespace AgriLib.Risk.StopTree.Odds

def echo (i : State) := !(alarm i)
def settle (x : State → ℝ) := observe echo (stop x) (stop x)
def contract (a : ℝ) := observe alarm
  (choose (settle (fun _ => a)) (settle hazard)) (settle (fun _ => 0))

abbrev Rule := (State → ℝ) → (State → Bool) → Bool → State → ℝ

/-- Every live terminal history recovers the Bayesian posterior.
We impose the same equality even on null cells with the library fallback. -/
def Calibrated (p : State → ℝ) (u : Rule) : Prop :=
  ∀ a, u (u p alarm a) echo (!a) = normalizeCell p alarm a

def repair (p : State → ℝ) (K : ℝ) : Rule := fun q b a =>
  if b (true,true) then tilt K q b a else normalizeCell p alarm (!a)

theorem repair_exact (p : State → ℝ) (K : ℝ) : Calibrated p (repair p K) := by
  intro a
  cases a <;> rfl

private theorem settle_allows (x y : State → ℝ) :
    (settle x).Allows y ↔ y = x := by
  simp [settle, Allows]

theorem contract_allows (a : ℝ) (y : State → ℝ) :
    (contract a).Allows y ↔ (chain a 1).Allows y := by
  unfold contract
  rw [Allows, chain, Allows, chain]
  simp only [Allows, settle_allows]

private theorem settle_value (q x : State → ℝ) (τ : ℝ)
    (hn : ∀ i, 0 ≤ q i) (hm : ∑ i, q i = 1) (ht : 0 < τ) (hu : τ ≤ 1) :
    (settle x).value q τ = (stop x).value q τ := by
  obtain ⟨_, _, y, hy, _, _, ey⟩ := (settle x).attain q τ hn ht (hu.trans_eq hm.symm)
  rw [(settle_allows x y).mp hy] at ey
  exact ey.symm.trans (delivery_value τ q x 0 hn ht (hu.trans_eq hm.symm)).symm

private theorem settle_restart (u : Rule) (q x : State → ℝ) (τ : ℝ) :
    restart u τ (settle x) q = {x} := by
  obtain ⟨z, hz⟩ := restart_nonempty u τ (settle x) q
  have ez := (settle_allows x z).mp (restart_allows u τ _ _ z hz)
  ext y
  rw [Finset.mem_singleton]
  constructor
  · intro hy
    exact (settle_allows x y).mp (restart_allows u τ _ _ y hy)
  · intro hy
    rw [hy.trans ez.symm]
    exact hz

theorem contract_restart (p : State → ℝ) (K τ a : ℝ) (hk : 1 ≤ K)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (ht : 0 < τ) (hu : τ ≤ 1) :
    restart (repair p K) τ (contract a) p = restart (tilt K) τ (chain a 1) p := by
  obtain ⟨hn, hm, _⟩ := bounded K hk p hp hs alarm true
  have e (b : Bool) : repair p K p alarm b = tilt K p alarm b := rfl
  unfold contract
  rw [restart, e, e, chain, restart, chain]
  simp only [restart, settle_restart, settle_value _ _ τ hn hm ht hu]

/-- For every finite target C, even two reports and unit-bounded
nonnegative losses permit a strictly larger ratio under exact repair. -/
theorem endpoint_failure (τ C : ℝ) (ht : 0 < τ) (hu : τ ≤ 1) (hc : 1 ≤ C) :
    ∃ (p : State → ℝ) (a : ℝ) (u : Rule),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ Calibrated p u ∧
      (∀ b, (∀ i, 0 ≤ u p alarm b i) ∧ (∑ i, u p alarm b i) = 1) ∧
      (contract a).observations = 2 ∧ (contract a).PositiveLeaves ∧
      (∀ y, (contract a).Allows y → ∀ i, y i ≤ 1) ∧
      0 < (contract a).value p τ ∧
      ∃ x ∈ restart u τ (contract a) p, C * (contract a).value p τ < tailMean p x τ := by
  let B := C + 1
  let K := B + 1
  have cb : C < B := lt_add_of_pos_right _ zero_lt_one
  have hb := hc.trans cb.le
  have bk : B < K := lt_add_of_pos_right _ zero_lt_one
  have hk := hb.trans bk.le
  have h : B * τ < K^(0+1) := by
    rw [pow_one]
    exact (mul_le_of_le_one_right (zero_le_one.trans hb) hu).trans_lt bk
  obtain ⟨p, a, _, hp, hs, _, hl, unit, pos, mem, cost⟩ :=
    sharp_chain K τ B 0 hk ht hu hb h
  have val : (contract a).value p τ = (chain a 1).value p τ := by
    obtain ⟨_, _, x, hx, _, _, ex⟩ := (contract a).attain p τ hp ht (hu.trans_eq hs.symm)
    obtain ⟨_, _, y, hy, _, _, ey⟩ := (chain a 1).attain p τ hp ht (hu.trans_eq hs.symm)
    exact le_antisymm (((contract a).value_le p τ ht y ((contract_allows a y).mpr hy)).trans_eq ey)
      (((chain a 1).value_le p τ ht x ((contract_allows a x).mp hx)).trans_eq ex)
  refine ⟨p, a, repair p K, hp, hs, repair_exact p K, ?_, ?_, ?_, ?_, pos.trans_eq val.symm,
    insured a, ?_, ?_⟩
  · intro b
    obtain ⟨hn, hm, _⟩ := bounded K hk p hp hs alarm b
    exact ⟨hn, hm⟩
  · simp [contract, settle, observations]
  · simp only [chain, PositiveLeaves] at hl
    simpa only [contract, settle, PositiveLeaves, and_self] using hl
  · intro y hy
    exact unit y ((contract_allows a y).mp hy)
  · rw [contract_restart p K τ a hk hp hs ht hu]
    exact mem
  · rw [val, cost]
    exact mul_lt_mul_of_pos_right cb pos

end AgriLib.Risk.StopTree.Odds
