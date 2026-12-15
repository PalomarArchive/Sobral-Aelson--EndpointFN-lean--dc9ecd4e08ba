module

public import EndpointFN.Foundation.ApertureSet
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Extending a local supporting paraboloid by increasing its opening

Outside the doubled ball, the distance from the new contact point absorbs
the local scale. The old global support then controls the quadratic term,
while the value and slope bounds control the affine correction.
-/

public section

open Metric Set
open scoped RealInnerProductSpace

namespace EndpointFN.Foundation

variable {n : ℕ} {K B : Set (Point n)} {v : Point n → ℝ} {y z p q : Point n}
  {M r C A : ℝ}

private theorem lower_contact_far {u : Point n → ℝ} {w : Point n} (hM : 0 < M)
    (hr : 0 < r) (hC : 1 ≤ C) (hA : 10*(C+1) ≤ A) (hzy : z ∈ closedBall y r)
    (hq : ‖q‖ ≤ C*M*r) (hw : w ∉ closedBall y (2*r))
    (h₀ : -(M/2)*‖w-y‖^2 ≤ u w) (h₁ : u z ≤ C*M*r^2) :
    -(A*M/2)*‖w-z‖^2 ≤ u w - u z - ⟪q,w-z⟫ := by
  have hC₀ : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hd : r ≤ ‖w-z‖ := by
    rw [← dist_eq_norm]
    linarith only [dist_triangle w z y, mem_closedBall.mp hzy, mt mem_closedBall.mpr hw]
  have he : ‖w-y‖ ≤ 2*‖w-z‖ := by
    rw [← dist_eq_norm] at hd
    rw [← dist_eq_norm, ← dist_eq_norm]
    linarith only [dist_triangle w z y, mem_closedBall.mp hzy, hd]
  have hold := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) he 2) hM.le
  have hval := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hd 2)
    (mul_pos hC₀ hM).le
  have ht : ‖q‖ ≤ C*M*‖w-z‖ := hq.trans (mul_le_mul_of_nonneg_left hd (mul_pos hC₀ hM).le)
  have hi := (le_trans (le_abs_self _) (abs_real_inner_le_norm q (w-z))).trans
    (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  have hap := mul_le_mul_of_nonneg_right (show 4*(C+1) ≤ A by linarith only [hA, hC])
    (show 0 ≤ M*‖w-z‖^2 by positivity)
  linarith only [hold, hval, hi, hap, h₀, h₁]

/-- Add the affine part back to a local lower contact, then reverse signs to
obtain an upper contact with slope −(p+q) on the entire set K. -/
theorem upper_contacts_neg_of_local (hM : 0 < M) (hr : 0 < r) (hr₄ : r ≤ 4)
    (hC : 1 ≤ C) (hA : 10*(C+1) ≤ A) (hz : z ∈ B) (hzy : z ∈ closedBall y r)
    (hp : ‖p‖ ≤ 2*M) (hq : ‖q‖ ≤ C*M*r) :
    let u := fun x => v x - v y - ⟪p,x-y⟫
    (∀ x ∈ K, -(M/2)*‖x-y‖^2 ≤ u x) → u z ≤ C*M*r^2 →
    (∀ w ∈ closedBall y (2*r), -(C*M/2)*‖w-z‖^2 ≤ u w - u z - ⟪q,w-z⟫) →
    z ∈ upper_contacts (-v) K B (A*M) (2*(A*M)) 0 := by
  intro u hglobal hval hlocal
  refine ⟨hz, -(p+q), ?_, ?_⟩
  · rw [norm_neg]
    refine (norm_add_le p q).trans ?_
    have hC₀ := zero_lt_one.trans_le hC
    have h₁ := mul_le_mul_of_nonneg_left hr₄ (mul_pos hC₀ hM).le
    have h₂ := mul_le_mul_of_nonneg_right (show 2+4*C ≤ 2*A by linarith only [hA, hC]) hM.le
    linarith only [hp, hq, h₁, h₂]
  intro w hw
  have he : -(A*M/2)*‖w-z‖^2 ≤ u w - u z - ⟪q,w-z⟫ := by
    by_cases h : w ∈ closedBall y (2*r)
    · refine le_trans ?_ (hlocal w h)
      have h₁ := mul_le_mul_of_nonneg_right (show C ≤ A by linarith only [hA, hC])
        (show 0 ≤ M*‖w-z‖^2 by positivity)
      linarith only [h₁]
    exact lower_contact_far hM hr hC hA hzy hq h (hglobal w hw) hval
  simp only [u, Pi.neg_apply, inner_neg_left, inner_add_left, inner_sub_right] at he ⊢
  linarith only [he]

end EndpointFN.Foundation

end
