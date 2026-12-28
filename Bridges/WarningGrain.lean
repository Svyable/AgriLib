-- SPDX-License-Identifier: 0BSD
import AgriLib.Sharing
import MathEconLibExamples.Choice.AidEntry

/-! A warning identifies a nonempty set of possible futures. Trucks and aid
are committed once per warning. Only disposal and later local plans adapt.
The current harvest and deliveries must be known for a literal pre-shipment
interpretation. Road limits are guaranteed through the shipment window. -/
noncomputable section
namespace WarningGrain
open AgriLib.Cooperative.Sharing MathEconLib.Examples.AidEntry
variable {I W : Type} [Fintype I] [DecidableEq I]
variable (C : Finset W) (hc : C.Nonempty) (a : W → I → Farm)
  (L : W → I → I → ℝ) (p : I → ℝ) (b : ℝ)

def committed : Prop :=
  ∃ (z : I → ℝ) (f : I → I → ℝ), z ∈ Set.Icc 0 p ∧ 0 ≤ f ∧
    (∑ i, z i) ≤ b ∧ ∀ w ∈ C, f ≤ L w ∧ ∀ i, survives (a w i) (receipt f i + z i)

def roads (i j : I) := C.inf' hc (fun w => L w i j)
def worst (i : I) := C.sup' hc (fun w => need (a w i))

omit [DecidableEq I] in
theorem collapse (hr : ∀ w ∈ C, ∀ i, ∀ t ∈ (a w i).future, 0 < t.1) :
    committed C a L p b ↔ (∀ w ∈ C, ∀ i, room (a w i)) ∧
      delivers (roads C hc L) (worst C hc a) p b := by
  have eq (f : I → I → ℝ) (z : I → ℝ) (i : I) :
      MathEconLib.Examples.AidEntry.residual (worst C hc a) f i ≤ z i ↔
      ∀ w ∈ C, need (a w i) ≤ receipt f i + z i := by
    rw [← Finset.sup'_le_iff hc (fun w => need (a w i))]
    unfold MathEconLib.Examples.AidEntry.residual worst receipt AgriLib.Logistics.hubBalance
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨z,f,hz,hf,hb,h⟩
    have u (w) (hw : w ∈ C) (i) :=
      (survives_iff _ (hr w hw i) _).mp ((h w hw).2 i)
    exact ⟨fun w hw i => (u w hw i).1, z,f,hz,
      ⟨hf,fun i j => (Finset.le_inf'_iff hc _).mpr fun w hw => (h w hw).1 i j⟩,
      hb,fun i => (eq f z i).mpr fun w hw => (u w hw i).2⟩
  · rintro ⟨hu,z,f,hz,⟨hf,hl⟩,hb,h⟩
    exact ⟨z,f,hz,hf,hb,fun w hw =>
      ⟨fun i j => (Finset.le_inf'_iff hc (fun v => L v i j)).mp (hl i j) w hw,
      fun i => (survives_iff _ (hr w hw i) _).mpr
        ⟨hu w hw i,(eq f z i).mp (h i) w hw⟩⟩⟩

theorem warningCuts (hr : ∀ w ∈ C, ∀ i, ∀ t ∈ (a w i).future, 0 < t.1)
    (hl : ∀ w ∈ C, ∀ i j, 0 ≤ L w i j) (hp : ∀ i, 0 ≤ p i) :
    committed C a L p b ↔ (∀ w ∈ C, ∀ i, room (a w i)) ∧
      ∀ S : Finset I, (∑ i ∈ S, worst C hc a i) - incoming (roads C hc L) S ≤
        min b (∑ i ∈ S, p i) := by
  rw [collapse C hc a L p b hr, delivers_iff (roads C hc L) (worst C hc a) p b (fun i j =>
    (Finset.le_inf'_iff hc _).mpr fun w hw => hl w hw i j) hp]

open AgriLib.SeasonsStorage
/-- One unidentified farm faces a one-tonne delivery next season. -/
def shock (w i : I) : Farm := ⟨0,1,0,0,1,[(1,0,if i = w then 1 else 0)]⟩

theorem staging (D : Finset I) (hd : D.Nonempty) (R : I → I → I → ℝ)
    (hn : ∀ w ∈ D, ∀ i j, 0 ≤ R w i j) :
    committed D shock R (fun _ => 1) b ↔ (D.card : ℝ) ≤ b := by
  have hr : ∀ w ∈ D, ∀ i, ∀ t ∈ (shock w i).future, 0 < t.1 := by simp [shock]
  have hu : ∀ w ∈ D, ∀ i, room (shock w i) := by
    intro w _ i
    by_cases h : i = w <;>
      simp [room,shock,removalCapacity,openingReserve,stockShortfall,h]
  have hneed (w i : I) : need (shock w i) = if i = w then 1 else 0 := by
    by_cases h : i = w <;>
      simp [need,balance,shock,openingReserve,stockShortfall,stockAfterFlow,retainedStock,h]
  have he (i : I) : worst D hd shock i = if i ∈ D then 1 else 0 := by
    apply le_antisymm
    · apply (Finset.sup'_le_iff hd _).mpr
      intro w hw
      rw [hneed]
      by_cases h : i = w
      · simp [h,hw]
      · simp [h]; split <;> simp
    · apply (Finset.le_sup'_iff hd).mpr
      by_cases h : i ∈ D
      · exact ⟨i,h,by simp [hneed,h]⟩
      · obtain ⟨w,hw⟩ := hd
        exact ⟨w,hw,by simp [hneed,h]; split <;> simp⟩
  have total : ∑ i, worst D hd shock i = (D.card : ℝ) := by
    simp_rw [he]
    rw [← Finset.sum_filter]
    simp
  constructor
  · intro h
    have cut := ((warningCuts D hd shock R (fun _ => 1) b hr hn
      (fun _ => zero_le_one)).mp h).2 Finset.univ
    simpa [incoming,total] using (le_min_iff.mp cut).1
  · intro h
    apply (collapse D hd shock R (fun _ => 1) b hr).mpr
    refine ⟨hu,worst D hd shock,0,⟨?_,?_⟩,⟨le_rfl,?_⟩,total.le.trans h,?_⟩
    · intro i
      simp only [Pi.zero_apply, he]
      split <;> simp
    · intro i
      rw [he]
      split <;> simp
    · exact fun i j => (Finset.le_inf'_iff hd _).mpr fun w hw => hn w hw i j
    · intro i
      simp [MathEconLib.Examples.AidEntry.residual]
end WarningGrain
