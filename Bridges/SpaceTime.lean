-- SPDX-License-Identifier: 0BSD
import AgriLib.Logistics
import AgriLib.SeasonsStorage
import MathEconLib.Optimization.FiniteLP
import Mathlib.Tactic.Linarith

/-! Dated grain markets. A carry arc is a shipment to a later date. A resource
can cap a single arc, or aggregate use across lots in the same silo. Replacements
serve unmet orders locally only. All quantities are divisible, disposal is free. -/
noncomputable section
namespace AgriLib.SpaceTime
open MathEconLib.Optimization.FiniteLP

structure Market (V A R : Type) where
  day : V → ℕ
  src : A → V
  dst : A → V
  causal : ∀ a, day (src a) ≤ day (dst a)
  keep : A → ℝ
  fraction : ∀ a, 0 ≤ keep a ∧ keep a ≤ 1
  cost : A → ℝ
  freight : ∀ a, 0 ≤ cost a
  load : R → A → ℝ
  usage : ∀ r a, 0 ≤ load r a
  grain : V → ℝ
  order : V → ℝ
  price : V → ℝ
  valid : ∀ v, 0 ≤ grain v ∧ 0 ≤ order v ∧ 0 ≤ price v

variable {V A R : Type} [Fintype V] [Fintype A] [Fintype R] [DecidableEq V]
variable (m : Market V A R) (K : R → ℝ)

def debit (v : V) (a : A) : ℝ :=
  (if m.src a = v then 1 else 0) - (if m.dst a = v then m.keep a else 0)

theorem carry (x r : ℝ) :
    Logistics.routeDelivered x r = SeasonsStorage.retainedStock x r := rfl

omit [Fintype V] [Fintype R] in
theorem balance (v : V) (f : A → ℝ) :
    (∑ a, debit m v a * f a) =
    (∑ a, if m.src a = v then f a else 0) -
    ∑ a, if m.dst a = v then Logistics.routeDelivered (f a) (m.keep a) else 0 := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  simp [debit, sub_mul, ite_mul, Logistics.routeDelivered]
  grind

/-- First component is grain served from the network. Second is gross dispatch. -/
def Plan (x : V ⊕ A → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧
  (∀ v, x (.inl v) + ∑ a, debit m v a * x (.inr a) ≤ m.grain v) ∧
  (∀ v, x (.inl v) ≤ m.order v) ∧
  ∀ r, ∑ a, m.load r a * x (.inr a) ≤ K r

def gain (x : V ⊕ A → ℝ) : ℝ :=
  (∑ v, m.price v * x (.inl v)) - ∑ a, m.cost a * x (.inr a)

def Prices (p : V ⊕ V ⊕ R → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧
  (∀ v, m.price v ≤ p (.inl v) + p (.inr (.inl v))) ∧
  ∀ a, m.keep a * p (.inl (m.dst a)) ≤
    m.cost a + p (.inl (m.src a)) + ∑ r, m.load r a * p (.inr (.inr r))

def bill (p : V ⊕ V ⊕ R → ℝ) : ℝ :=
  (∑ v, m.grain v * p (.inl v)) +
    ((∑ v, m.order v * p (.inr (.inl v))) + ∑ r, K r * p (.inr (.inr r)))

def rows : Matrix (V ⊕ V ⊕ R) (V ⊕ A) ℝ :=
  Matrix.of <| Sum.elim
    (fun v => Sum.elim (fun w => if w = v then 1 else 0) (debit m v))
    (Sum.elim (fun v => Sum.elim (fun w => if w = v then 1 else 0) (fun _ => 0))
      (fun r => Sum.elim (fun _ => 0) (m.load r)))

def rhs : V ⊕ V ⊕ R → ℝ := Sum.elim m.grain (Sum.elim m.order K)
def reward : V ⊕ A → ℝ := Sum.elim m.price (fun a => -m.cost a)

omit [Fintype R] in
theorem primal (x : V ⊕ A → ℝ) : Feasible (rows m) (rhs m K) x ↔ Plan m K x := by
  simp [Feasible, Plan, Matrix.mulVec, dotProduct, rows, rhs, Sum.forall,
    Fintype.sum_sum_type, ite_mul]

omit [Fintype A] in
theorem dual (p : V ⊕ V ⊕ R → ℝ) : Covers (rows m) (reward m) p ↔ Prices m p := by
  simp [Covers, Prices, Matrix.mulVec, dotProduct, rows, reward, Sum.forall,
    Fintype.sum_sum_type, debit, sub_mul, ite_mul, Finset.sum_sub_distrib]
  grind

omit [Fintype R] [DecidableEq V] in
theorem income (x : V ⊕ A → ℝ) : dotProduct (reward m) x = gain m x := by
  simp [dotProduct, reward, Fintype.sum_sum_type, gain, Finset.sum_neg_distrib, sub_eq_add_neg]

omit [Fintype A] [DecidableEq V] in
theorem valuation (p : V ⊕ V ⊕ R → ℝ) : dotProduct (rhs m K) p = bill m K p := by
  simp [dotProduct, rhs, Fintype.sum_sum_type, bill]

theorem bound {x : V ⊕ A → ℝ} {p : V ⊕ V ⊕ R → ℝ}
    (hx : Plan m K x) (hp : Prices m p) : gain m x ≤ bill m K p := by
  rw [← income, ← valuation]
  exact weak ((primal m K x).mpr hx) ((dual m p).mpr hp)

def localOnly : V ⊕ A → ℝ :=
  Sum.elim (fun v => min (m.grain v) (m.order v)) (fun _ => 0)

omit [Fintype R] in
theorem isolated (hK : ∀ r, 0 ≤ K r) : Plan m K (localOnly m) ∧
    ∀ y, Plan m K y → (∀ a, y (.inr a) = 0) → gain m y ≤ gain m (localOnly m) := by
  constructor
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rintro (v|a)
      · exact le_min (m.valid v).1 (m.valid v).2.1
      · exact le_rfl
    · intro v
      simp [localOnly]
    · intro v
      exact min_le_right _ _
    · intro r
      simpa [localOnly] using hK r
  · intro y hy hz
    simp only [gain, localOnly, Sum.elim_inl, Sum.elim_inr, hz]
    exact sub_le_sub (by
      apply Finset.sum_le_sum
      intro v _
      exact mul_le_mul_of_nonneg_left
        (le_min (by simpa [hz] using hy.2.1 v) (hy.2.2.1 v)) (m.valid v).2.2) le_rfl

/-- Replacement expenditure avoided net of all shipping and storage charges,
compared with serving what is possible at each site-date in isolation. -/
def savings (x : V ⊕ A → ℝ) : ℝ := gain m x - gain m (localOnly m)

theorem exact_value (hK : ∀ r, 0 ≤ K r) :
    ∃ x p, Plan m K x ∧ Prices m p ∧
      savings m x = bill m K p - gain m (localOnly m) ∧
      0 ≤ savings m x ∧
      (∀ y, Plan m K y → savings m y ≤ savings m x) ∧
      ∀ q, Prices m q → bill m K p ≤ bill m K q := by
  let q : V ⊕ V ⊕ R → ℝ := Sum.elim (fun _ => 0) (Sum.elim m.price (fun _ => 0))
  have hq : Prices m q := by
    refine ⟨?_, ?_, ?_⟩
    · rintro (v|v|r)
      · exact le_rfl
      · exact (m.valid v).2.2
      · exact le_rfl
    · intro v
      simp [q]
    · intro a
      simpa [q] using m.freight a
  have h0 := (isolated m K hK).1
  obtain ⟨x,p,hx,hp,e⟩ := strong ((primal m K _).mpr h0)
    (c := reward m) ⟨_, fun _ hy => weak hy ((dual m q).mpr hq)⟩
  rw [income, valuation] at e
  have X := (primal m K x).mp hx
  have P := (dual m p).mp hp
  refine ⟨x,p,X,P,by rw [savings,e], ?_, ?_, ?_⟩
  · rw [savings,e]
    exact sub_nonneg.mpr (bound m K h0 P)
  · intro y hy
    exact sub_le_sub ((bound m K hy P).trans_eq e.symm) le_rfl
  · intro z hz
    exact e.symm.trans_le (bound m K X hz)

/-- A tight price certificate caps willingness to pay for a capacity change.
This need not be equality after another resource becomes binding. -/
theorem upgrade {x y : V ⊕ A → ℝ} {p : V ⊕ V ⊕ R → ℝ}
    (hp : Prices m p) (tight : gain m x = bill m K p)
    (J : R → ℝ) (hy : Plan m J y) :
    savings m y - savings m x ≤ ∑ r, (J r - K r) * p (.inr (.inr r)) := by
  have h := bound m J hy hp
  simp only [savings, tight, bill, sub_mul, Finset.sum_sub_distrib] at *
  linarith

end AgriLib.SpaceTime
