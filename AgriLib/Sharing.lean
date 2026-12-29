-- SPDX-License-Identifier: 0BSD
module

public import AgriLib.ControlledRemoval
public import AgriLib.Logistics
import Mathlib.Tactic.Linarith

/-! One joint settlement after the current harvest and before today's
delivery. Transport is lossless. Each subsequent season is local. -/

@[expose] public noncomputable section
namespace AgriLib.Cooperative.Sharing
open AgriLib.SeasonsStorage AgriLib.Logistics

/-- The first row is settled jointly. The tail has no more imports. -/
structure Farm where
  stock : ℝ
  kept : ℝ
  harvest : ℝ
  due : ℝ
  capacity : ℝ
  future : List (ℝ × ℝ × ℝ)

/-- Current balance before transfers, possibly negative. -/
def balance (a : Farm) : ℝ := stockAfterFlow a.stock a.kept a.harvest a.due

/-- A negative need is grain available for other farms. -/
def need (a : Farm) : ℝ := openingReserve a.future - balance a

/-- The incoming opening stock fits and each future suffix can fit. -/
def room (a : Farm) : Prop :=
  0 ≤ a.stock ∧ a.stock ≤ a.capacity ∧ removalCapacity a.future ≤ a.capacity

/-- The net receipt x may be negative. Allow excess to be removed now. -/
def survives (a : Farm) (x : ℝ) : Prop :=
  0 ≤ a.stock ∧ a.stock ≤ a.capacity ∧ ∃ y q,
    y ≤ balance a + x ∧ removalPlan a.capacity a.future y q

theorem survives_iff (a : Farm) (hr : ∀ t ∈ a.future, 0 < t.1) (x : ℝ) :
    survives a x ↔ room a ∧ need a ≤ x := by
  unfold survives room need
  constructor
  · rintro ⟨hs,hc,y,q,hy,hp⟩
    obtain ⟨hl,_,hu⟩ := removalPlan_necessary a.future hr hp
    exact ⟨⟨hs,hc,hu⟩,by linarith⟩
  · rintro ⟨⟨hs,hc,hu⟩,hx⟩
    have hb := (reserve_le_removalCapacity a.future).trans hu
    exact ⟨hs,hc,_,_,by linarith,overflow_attains a.future hr le_rfl hb hu⟩

variable {I : Type*} [Fintype I]

/-- Incoming minus outgoing tonnes. Relay is allowed within the window. -/
def receipt (f : I → I → ℝ) (i : I) : ℝ :=
  hubBalance 0 (fun j => f j i) (f i) 0

def shares (a : I → Farm) (L : I → I → ℝ) : Prop :=
  ∃ f ∈ Set.Icc 0 L, ∀ i, survives (a i) (receipt f i)

/-- Local emergency purchase needed for the chosen routes. -/
def purchase (a : I → Farm) (f : I → I → ℝ) (i : I) : ℝ :=
  stockShortfall (receipt f i) (need (a i))

theorem purchase_le_iff (a : I → Farm) (f : I → I → ℝ) (i : I)
    (hr : ∀ t ∈ (a i).future, 0 < t.1) (hc : room (a i)) (z : ℝ) :
    purchase a f i ≤ z ↔ 0 ≤ z ∧ survives (a i) (receipt f i + z) := by
  rw [purchase,stockShortfall,max_le_iff,survives_iff _ hr,and_iff_right hc]
  exact and_congr_right fun _ => by constructor <;> intro h <;> linarith

/-- Distance times unit tariff, plus purchases at local prices. -/
def bill (a : I → Farm) (price : I → ℝ) (distance tariff f : I → I → ℝ) : ℝ :=
  ∑ i, (price i * purchase a f i + ∑ j, routeCost (f i j) (distance i j) (tariff i j) 0)

end AgriLib.Cooperative.Sharing
