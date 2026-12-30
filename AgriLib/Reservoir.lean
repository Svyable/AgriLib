-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.WaterIrrigation
import Mathlib.Tactic.Linarith

/-!
# A028 • Reservoir guarantees with a shared budget of dry weather

A date has two possible net draws in volume units. Positive draws consume water,
negative draws refill the reservoir. The stressed draw costs a specified number
of budget units. A unit cost on every date gives a cap on the number of shocks.
Stress can be less damaging than the normal draw and can cost zero.

Flows net within a date. After seeing that date's draw the operator can spill
any excess, but cannot borrow from later dates. No advance knowledge of the
future path is allowed. Capacity constrains opening stock and all carryovers.
-/

@[expose] public noncomputable section
namespace AgriLib.WaterIrrigation

/-- Under a viable pre-release reserve the clipped bound is exact. -/
theorem safeReservoirRelease_iff (s i r l q : ℝ) (h : r + l ≤ s + i) :
    q ≤ safeReservoirRelease s i r l ↔ r ≤ s + i - l - q := by
  rw [safeReservoirRelease, max_eq_right (by linarith : 0 ≤ s + i - r - l)]
  constructor <;> intro hq <;> linarith

/-- A zero release limit can hide an infeasible reserve. -/
theorem no_safe_release (s i r l q : ℝ) (h : s + i < r + l) (hq : 0 ≤ q) :
    s + i - l - q < r := by
  linarith

/-- Single-period operator certificate without a pre-feasibility assumption. -/
theorem reserve_balance_iff (s i rain q e seep r : ℝ) (hq : 0 ≤ q) :
    r ≤ waterBalance s i rain q e seep ↔
      r + (e + seep) ≤ s + (i + rain) ∧
      q ≤ safeReservoirRelease s (i + rain) r (e + seep) := by
  unfold waterBalance
  constructor
  · intro h
    have hv : r + (e + seep) ≤ s + (i + rain) := by linarith
    exact ⟨hv, (safeReservoirRelease_iff _ _ _ _ _ hv).2 (by linarith)⟩
  · rintro ⟨hv, h⟩
    have := (safeReservoirRelease_iff _ _ _ _ _ hv).1 h
    linarith

namespace Drought

structure Day where
  normal : ℝ
  stress : ℝ
  cost : ℕ

/-- Today's draw and remaining budget for one admissible outcome. -/
def Step (d : Day) (b : ℕ) (x : ℝ) (k : ℕ) : Prop :=
  (x = d.normal ∧ k = b) ∨ (d.cost ≤ b ∧ x = d.stress ∧ k = b - d.cost)

/-- Signed draw corresponding to the native balance equation. -/
def draw (i rain q e seep : ℝ) : ℝ := q + e + seep - i - rain

theorem carry_balance (s i rain q e seep : ℝ) :
    s - draw i rain q e seep = waterBalance s i rain q e seep := by
  unfold draw waterBalance
  linarith

/-- Operator moves after the current draw, before the rest of the weather. -/
def Serves (C : ℝ) : List Day → ℕ → ℝ → Prop
  | [], _, s => 0 ≤ s ∧ s ≤ C
  | d :: ds, b, s => 0 ≤ s ∧ s ≤ C ∧ ∀ x k, Step d b x k →
      ∃ t, t ≤ s - x ∧ Serves C ds k t

/-- Opening requirement. This recurrence uses no capacity parameter. -/
def need : List Day → ℕ → ℝ
  | [], _ => 0
  | d :: ds, b =>
    let a := max 0 (d.normal + need ds b)
    if d.cost ≤ b then max a (d.stress + need ds (b - d.cost)) else a

/-- An adversary can always wait at zero cost until any given suffix. -/
def tank : List Day → ℕ → ℝ
  | [], _ => 0
  | d :: ds, b => max (need (d :: ds) b) (tank ds b)

theorem need_step (d : Day) (ds : List Day) (b : ℕ) (s : ℝ) :
    need (d :: ds) b ≤ s ↔
      0 ≤ s ∧ ∀ x k, Step d b x k → need ds k ≤ s - x := by
  by_cases h : d.cost ≤ b
  · simp only [need, ite_eq_left h, max_le_iff]
    constructor
    · rintro ⟨⟨hs, hn⟩, hd⟩
      refine ⟨hs, ?_⟩
      rintro x k (⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩) <;> linarith
    · rintro ⟨hs, hu⟩
      have hn := hu d.normal b (Or.inl ⟨rfl, rfl⟩)
      have hd := hu d.stress (b - d.cost) (Or.inr ⟨h, rfl, rfl⟩)
      exact ⟨⟨hs, by linarith⟩, by linarith⟩
  · simp only [need, ite_eq_right h, max_le_iff]
    constructor
    · rintro ⟨hs, hn⟩
      refine ⟨hs, ?_⟩
      rintro x k (⟨rfl, rfl⟩ | ⟨hc, _, _⟩)
      · linarith
      · exact (h hc).elim
    · rintro ⟨hs, hu⟩
      have hn := hu d.normal b (Or.inl ⟨rfl, rfl⟩)
      exact ⟨hs, by linarith⟩

theorem need_mono (ds : List Day) : Monotone (need ds) := by
  induction ds with
  | nil => intro b c _; exact le_rfl
  | cons d ds ih =>
    intro b c h
    have hu := (need_step d ds c _).mp le_rfl
    refine (need_step d ds b _).2 ⟨hu.1, ?_⟩
    rintro x k (⟨rfl, rfl⟩ | ⟨hc, rfl, rfl⟩)
    · exact (ih h).trans (hu.2 _ _ (Or.inl ⟨rfl, rfl⟩))
    · exact (ih (Nat.sub_le_sub_right h d.cost)).trans
        (hu.2 _ _ (Or.inr ⟨hc.trans h, rfl, rfl⟩))

theorem tank_mono (ds : List Day) : Monotone (tank ds) := by
  induction ds with
  | nil => intro b c _; exact le_rfl
  | cons d ds ih =>
    intro b c h
    rw [tank, tank]
    exact max_le_max (need_mono _ h) (ih h)

theorem need_le_tank (ds : List Day) (b : ℕ) : need ds b ≤ tank ds b := by
  cases ds with
  | nil => exact le_rfl
  | cons d ds => rw [tank]; exact le_max_left _ _

/-- Exact safe opening interval and the independent capacity obstruction.
In the reverse implication even the maximum available carry works. -/
theorem serves_iff (C : ℝ) (ds : List Day) (b : ℕ) (s : ℝ) :
    Serves C ds b s ↔ need ds b ≤ s ∧ s ≤ C ∧ tank ds b ≤ C := by
  induction ds generalizing b s with
  | nil =>
    simp only [Serves, need, tank]
    exact ⟨fun h => ⟨h.1, h.2, h.1.trans h.2⟩, fun h => ⟨h.1, h.2.1⟩⟩
  | cons d ds ih =>
    rw [Serves, tank, max_le_iff]
    constructor
    · rintro ⟨hs, hC, hu⟩
      have hn : need (d :: ds) b ≤ s := by
        refine (need_step d ds b s).2 ⟨hs, ?_⟩
        intro x k hx
        obtain ⟨t, ht, hv⟩ := hu x k hx
        exact ((ih k t).1 hv).1.trans ht
      obtain ⟨t, _, hv⟩ := hu d.normal b (Or.inl ⟨rfl, rfl⟩)
      exact ⟨hn, hC, hn.trans hC, ((ih b t).1 hv).2.2⟩
    · rintro ⟨hn, hC, _, ht⟩
      obtain ⟨hs, hu⟩ := (need_step d ds b s).1 hn
      refine ⟨hs, hC, ?_⟩
      intro x k hx
      have hk : k ≤ b := by
        rcases hx with ⟨_, rfl⟩ | ⟨_, _, rfl⟩
        · exact le_rfl
        · exact Nat.sub_le _ _
      have hc := (tank_mono ds hk).trans ht
      exact ⟨min C (s - x), min_le_right _ _, (ih _ _).2
        ⟨le_min ((need_le_tank ds k).trans hc) (hu x k hx), min_le_left _ _, hc⟩⟩

theorem least_tank (ds : List Day) (b : ℕ) :
    IsLeast {C | ∃ s, Serves C ds b s} (tank ds b) :=
  ⟨⟨need ds b, (serves_iff _ _ _ _).2 ⟨le_rfl, need_le_tank ds b, le_rfl⟩⟩,
    fun C ⟨s, hs⟩ => ((serves_iff C ds b s).1 hs).2.2⟩

theorem least_opening (ds : List Day) (b : ℕ) (C : ℝ) (h : tank ds b ≤ C) :
    IsLeast {s | Serves C ds b s} (need ds b) :=
  ⟨(serves_iff _ _ _ _).2 ⟨le_rfl, (need_le_tank ds b).trans h, h⟩,
    fun s hs => ((serves_iff C ds b s).1 hs).1⟩

/-- Feasible draw over an initial segment, including stopping immediately. -/
def Front : List Day → ℕ → ℝ → Prop
  | [], _, z => z = 0
  | d :: ds, b, z => z = 0 ∨
    ∃ x k y, Step d b x k ∧ Front ds k y ∧ z = x + y

/-- Feasible draw over a contiguous interval, with no earlier stress needed. -/
def Window : List Day → ℕ → ℝ → Prop
  | [], _, z => z = 0
  | d :: ds, b, z => Front (d :: ds) b z ∨ Window ds b z

/-- An actual admissible prefix attains the opening requirement. -/
theorem worst_front (ds : List Day) (b : ℕ) :
    IsGreatest {z | Front ds b z} (need ds b) := by
  induction ds generalizing b with
  | nil =>
    constructor
    · exact Eq.refl (0 : ℝ)
    · intro z hz
      change z = 0 at hz
      exact hz.le
  | cons d ds ih =>
    constructor
    · change Front (d :: ds) b (need (d :: ds) b)
      have hn : Front (d :: ds) b (max 0 (d.normal + need ds b)) := by
        rw [Front]
        rcases le_total 0 (d.normal + need ds b) with h | h
        · rw [max_eq_right h]
          exact Or.inr ⟨_, _, _, Or.inl ⟨rfl, rfl⟩, (ih b).1, rfl⟩
        · exact Or.inl (max_eq_left h)
      by_cases hc : d.cost ≤ b
      · simp only [need, ite_eq_left hc]
        rcases le_total (max 0 (d.normal + need ds b)) (d.stress + need ds (b - d.cost))
          with h | h
        · rw [max_eq_right h, Front]
          exact Or.inr ⟨_, _, _, Or.inr ⟨hc, rfl, rfl⟩, (ih _).1, rfl⟩
        · rw [max_eq_left h]
          exact hn
      · simp only [need, ite_eq_right hc]
        exact hn
    · intro z hz
      have hu := (need_step d ds b _).mp le_rfl
      change Front (d :: ds) b z at hz
      rw [Front] at hz
      rcases hz with rfl | ⟨x, k, y, hx, hy, rfl⟩
      · exact hu.1
      · have bound := ((ih k).2 hy).trans (hu.2 x k hx)
        linarith

/-- Tank sizing is exactly the largest feasible contiguous draw, including
its witness. Two different intervals may certify the two different bounds. -/
theorem worst_window (ds : List Day) (b : ℕ) :
    IsGreatest {z | Window ds b z} (tank ds b) := by
  induction ds with
  | nil =>
    constructor
    · exact Eq.refl (0 : ℝ)
    · intro z hz
      change z = 0 at hz
      exact hz.le
  | cons d ds ih =>
    have hf := worst_front (d :: ds) b
    rw [tank]
    constructor
    · change Window (d :: ds) b _
      rw [Window]
      rcases le_total (need (d :: ds) b) (tank ds b) with h | h
      · rw [max_eq_right h]
        exact Or.inr ih.1
      · rw [max_eq_left h]
        exact Or.inl hf.1
    · intro z hz
      change Window (d :: ds) b z at hz
      rw [Window] at hz
      rcases hz with h | h
      · exact (hf.2 h).trans (le_max_left _ _)
      · exact (ih.2 h).trans (le_max_right _ _)

/-- No policy search remains. Each obstruction is a single interval or
an initial overfill. All tests together suffice even without foresight. -/
theorem serves_iff_intervals (C : ℝ) (ds : List Day) (b : ℕ) (s : ℝ) :
    Serves C ds b s ↔ (∀ z, Front ds b z → z ≤ s) ∧ s ≤ C ∧
      ∀ z, Window ds b z → z ≤ C := by
  rw [serves_iff]
  have hf := worst_front ds b
  have hw := worst_window ds b
  exact ⟨fun ⟨hn, hs, ht⟩ => ⟨fun _ h => (hf.2 h).trans hn, hs,
    fun _ h => (hw.2 h).trans ht⟩,
    fun ⟨hn, hs, ht⟩ => ⟨hn _ hf.1, hs, ht _ hw.1⟩⟩

end Drought
end AgriLib.WaterIrrigation
