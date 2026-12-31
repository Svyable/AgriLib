-- SPDX-License-Identifier: 0BSD
import Advance
import Mathlib.Tactic.Linarith

noncomputable section
namespace AgriLib.Interaction
open SpaceTime Advance MathEconLib.Optimization.FiniteLP
variable {W V A R : Type} [Fintype W] [Fintype V] [Fintype A] [Fintype R]
  [DecidableEq W] [DecidableEq V] [DecidableEq A]
variable (m : W → Market V A R) (μ : W → ℝ)
  (K J : W → R → ℝ) (h g : W → A → ℕ)

/-- Price just the changed right hand sides. All unchanged rows cancel. -/
def rent (p : W × (V ⊕ V ⊕ R) → ℝ) :=
  dotProduct (limits m J) p - dotProduct (limits m K) p

def certified (x : W × (V ⊕ A) → ℝ) (p : W × (V ⊕ V ⊕ R) → ℝ) :=
  Best m K μ h x ∧ (∃ q, Supports (blocks m) (ties h) (returns m μ) p q) ∧
    benefit m μ x = dotProduct (limits m K) p

theorem exists_cert (k : ∀ w r, 0 ≤ K w r) (u : ∀ w, 0 ≤ μ w) :
    ∃ x p, certified m μ K h x p := by
  obtain ⟨x,p,q,b,c,e⟩ := attain m K μ h k u
  exact ⟨x,p,b,⟨q,c⟩,e⟩

theorem cross {x y p} (a : certified m μ K h x p) (b : Policy m J h y) :
    benefit m μ y - benefit m μ x ≤ rent m K J p := by
  obtain ⟨_,⟨q,c⟩,e⟩ := a
  have t := weak_mixed ((encode m J h y).mpr b) c
  rw [total_return, zero_dotProduct, add_zero] at t
  rw [e, rent]
  exact sub_le_sub t le_rfl

/-- The two lower/upper comparisons certify strict signs whenever the
corresponding endpoint price intervals are disjoint. -/
theorem bracket {x y z t p q s u}
    (a : certified m μ K h x p) (b : certified m μ J h y q)
    (c : certified m μ K g z s) (d : certified m μ J g t u) :
    let delta := (benefit m μ t - benefit m μ y) - (benefit m μ z - benefit m μ x)
    rent m K J u - rent m K J p ≤ delta ∧ delta ≤ rent m K J s - rent m K J q := by
  have X := cross m μ K J h a b.1.1
  have Y := cross m μ J K h b a.1.1
  have Z := cross m μ K J g c d.1.1
  have T := cross m μ J K g d c.1.1
  dsimp only
  unfold rent at *
  constructor <;> linarith
end AgriLib.Interaction
