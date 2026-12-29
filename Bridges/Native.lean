-- SPDX-License-Identifier: 0BSD
module
public import Three
public import AgriLib.Bandwidth
public import WaveLib.Seed.Quantization
public import EnergyLib.Storage.PrefixCapacity
import Mathlib.Tactic.Linarith

open WaveLib.Quantization EnergyLib.Storage
@[expose] public section
namespace GrainWarning
variable {S I : Type} [Fintype I] (d : S → I → Rows) (route : (I → ℝ) → Prop)

/-- The ideal unsigned word has at least the required number of levels
iff its fixed word length meets the design threshold (spare codes allowed). -/
theorem word_iff (B : ℝ) (h : ∃ n, 0 < n ∧ reliable d route n B) (b : ℕ) :
    reliable d route (uniformLevels b) B ↔ Nat.clog 2 (symbols d route B h) ≤ b :=
  bits_iff d route B h b

/-- Hold one kWh per tonne of dispatched load in reserve, in addition
to a prescribed signed battery schedule. The initial charge may be chosen
after the message. The reserve is held throughout, not consumed each step. -/
theorem battery_iff (n b : ℕ) (net : ℕ → ℝ) (C : ℝ)
    (h : ∃ k, 0 < k ∧ reliable d route k (C - requiredCapacity n 0 net)) :
    (∃ (e : S → Fin (uniformLevels b)) (x : Fin (uniformLevels b) → I → ℝ),
      ∀ m, route (x m) ∧
        (∃ initial state, Feasible n (∑ i, x m i) C initial net state) ∧
        ∀ s, e s = m → ∀ i, AgriLib.SeasonsStorage.coversSchedule (d s i) (x m i)) ↔
      Nat.clog 2 (symbols d route _ h) ≤ b := by
  rw [← word_iff d route _ h b]
  unfold reliable design
  apply exists_congr
  intro e
  apply exists_congr
  intro x
  apply forall_congr'
  intro m
  rw [free_initial_iff]
  apply and_congr_right
  intro _
  apply and_congr_left
  intro _
  unfold requiredCapacity
  constructor <;> intro hh <;> linarith

/-- Stock and fleet are in tonnes. A tonne requires r kWh held in reserve.
A separate initial charge may be chosen for each received word. -/
def powered (n b : ℕ) (net : ℕ → ℝ) (stock fleet C r : ℝ) : Prop :=
  ∃ (e : S → Fin (uniformLevels b)) (x : Fin (uniformLevels b) → I → ℝ),
    ∀ m, route (x m) ∧
      ((∑ i, x m i) ≤ stock ∧ (∑ i, x m i) ≤ fleet ∧
        ∃ initial state, Feasible n ((∑ i, x m i) * r) C initial net state) ∧
      ∀ s, e s = m → ∀ i, AgriLib.SeasonsStorage.coversSchedule (d s i) (x m i)

/-- The joint limit includes infeasible instances. No prior existence
of a sufficiently informative word is assumed. -/
theorem powered_iff (n b : ℕ) (net : ℕ → ℝ) (stock fleet C r : ℝ) (hr : 0 < r) :
    powered d route n b net stock fleet C r ↔
      reliable d route (uniformLevels b)
        (min stock (min fleet ((C - requiredCapacity n 0 net) / r))) := by
  unfold powered reliable design
  apply exists_congr
  intro e
  apply exists_congr
  intro x
  apply forall_congr'
  intro m
  rw [free_initial_iff, le_min_iff, le_min_iff, le_div_iff₀ hr]
  apply and_congr_right
  intro _
  apply and_congr_left
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  unfold requiredCapacity
  constructor <;> intro hh <;> linarith

/-- The complete three-district word-length frontier, with equality at
each resource boundary. Here q measures usable dispatch in tonnes. -/
theorem powered_three (n b : ℕ) (net : ℕ → ℝ) (stock fleet C r : ℝ) (hr : 0 < r) :
    powered shock (fun _ => True) n b net stock fleet C r ↔
      let q := min stock (min fleet ((C - requiredCapacity n 0 net) / r))
      2 ≤ q ∧ (q < 4 → 2 ≤ b) ∧ (q < 6 → 1 ≤ b) := by
  rw [powered_iff _ _ _ _ _ _ _ _ _ hr]
  exact Three.bits b _

#print axioms design_iff
#print axioms curve_iff
#print axioms more
#print axioms bits_iff
#print axioms finite_iff
#print axioms word_iff
#print axioms battery_iff
#print axioms powered_iff
#print axioms powered_three
end GrainWarning
