module

public import EndpointFN.Frozen.C1HolderLoc
public import EndpointFN.Frozen.Excess
import EndpointFN.Foundation.HomogeneousAffine
import EndpointFN.Foundation.SecondDifferences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From second differences to affine excess

For fixed interior bounds, the constant used in §2 is chosen before
the function. Only the bound on the three-quarter ball enters that constant.
-/

public section

open Metric MeasureTheory Set
open scoped ENNReal

namespace EndpointFN.Foundation

/-- Interior estimates on second differences give local regularity and one affine
excess bound. The step thresholds and coefficients may vary with the inner radius. -/
theorem exists_affine_bound_of_second_difference (n : ℕ) {a : ℝ}
    (ha : 0 < a) (ha' : a < 1) (ρ K : Ioo (0 : ℝ) 1 → ℝ)
    (hρ : ∀ t, 0 < ρ t) (hK : ∀ t, 0 ≤ K t) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ u : Point n → ℝ,
      ContinuousOn u (ball 0 1) → MemLp u ⊤ (volume.restrict (ball 0 1)) →
      (∀ t : Ioo (0 : ℝ) 1, ∀ y ∈ ball 0 t.val, ∀ v, ‖v‖ < ρ t →
        |u (y + v) + u (y - v) - 2 * u y| ≤
          K t * (eLpNorm u ⊤ (volume.restrict (ball 0 1))).toReal * ‖v‖ ^ (1 + a)) →
      c1_holder_loc (ball 0 1) u a ∧
        ∀ r : ℝ, 0 < r → r < 1 →
          excess (ball 0 r) u ≤ ENNReal.ofReal (H * r ^ (1 + a)) *
            eLpNorm u ⊤ (volume.restrict (ball 0 1)) := by
  let t : Ioo (0 : ℝ) 1 := ⟨3 / 4, by constructor <;> norm_num⟩
  obtain ⟨C, hC, hgrad⟩ := exists_gradient_holder_on_ball_of_second_difference ha
    (hK t) (by norm_num : (1 : ℝ) / 2 < 3 / 4) t.property.2.le (hρ t)
  obtain ⟨H, hH, hexcess⟩ := exists_homogeneous_affine_bound n ha ha' hC
  refine ⟨H, hH, ?_⟩
  intro u hc hu hd
  have hloc : c1_holder_loc (ball 0 1) u a := by
    apply c1_holder_loc_of_second_difference ha hc hu
    intro s hs hs'
    let z : Ioo (0 : ℝ) 1 := ⟨s, hs, hs'⟩
    exact ⟨ρ z, _, hρ z, mul_nonneg (hK z) ENNReal.toReal_nonneg, hd z⟩
  exact ⟨hloc, hexcess u hu.eLpNorm_lt_top hloc.1 (hgrad n u hc hu (hd t)).2⟩

/-- Evaluate the increment at the two base points `y` and `y - v`. The gap between
the radii ensures the latter still lies in the ball where the estimate is available. -/
theorem second_difference_of_holder_increments {n : ℕ} {u : Point n → ℝ}
    {a β γ K s t ρ : ℝ} (hpow : β + γ = 1 + a) (hK : 0 ≤ K) (hst : s < t)
    (hinc : ∀ v, 0 < ‖v‖ → ‖v‖ < ρ → ∀ x ∈ ball 0 t, ∀ z ∈ ball 0 t,
      |(u (x + v) - u x) - (u (z + v) - u z)| ≤ K * ‖v‖ ^ β * dist x z ^ γ) :
    ∀ y ∈ ball 0 s, ∀ v, ‖v‖ < min ρ (t - s) →
      |u (y + v) + u (y - v) - 2 * u y| ≤ K * ‖v‖ ^ (1 + a) := by
  intro y hy v hv
  rcases eq_or_ne v 0 with rfl | hne
  · rw [add_zero, sub_zero, two_mul, sub_self, abs_zero]
    exact mul_nonneg hK (Real.rpow_nonneg (norm_nonneg _) _)
  have hz : y - v ∈ ball 0 t := by
    apply (ball_subset_ball' (x := y) (y := 0) (ε₁ := t - s)
      ((add_le_add le_rfl (mem_ball.mp hy).le).trans_eq (sub_add_cancel _ _)))
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
    exact (lt_min_iff.mp hv).2
  have hv' := norm_pos_iff.mpr hne
  have h := hinc v hv' (lt_min_iff.mp hv).1 y (ball_subset_ball hst.le hy) (y - v) hz
  rw [sub_add_cancel, dist_eq_norm, sub_sub_cancel, mul_assoc, ← Real.rpow_add hv', hpow] at h
  rw [show u (y + v) + u (y - v) - 2 * u y =
    (u (y + v) - u y) - (u y - u (y - v)) by ring]
  exact h

/-- Hölder estimates on increments with combined order `1 + a` imply the same
quantitative affine bound, with all constants chosen before the function. -/
theorem exists_affine_bound_of_holder_increments (n : ℕ) {a β γ : ℝ}
    (ha : 0 < a) (ha' : a < 1) (hpow : β + γ = 1 + a) (ρ K : Ioo (0 : ℝ) 1 → ℝ)
    (hρ : ∀ t, 0 < ρ t) (hK : ∀ t, 0 ≤ K t) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ u : Point n → ℝ,
      ContinuousOn u (ball 0 1) → MemLp u ⊤ (volume.restrict (ball 0 1)) →
      (∀ t : Ioo (0 : ℝ) 1, ∀ v, 0 < ‖v‖ → ‖v‖ < ρ t →
        ∀ x ∈ ball 0 t.val, ∀ z ∈ ball 0 t.val,
          |(u (x + v) - u x) - (u (z + v) - u z)| ≤
            K t * (eLpNorm u ⊤ (volume.restrict (ball 0 1))).toReal *
              ‖v‖ ^ β * dist x z ^ γ) →
      c1_holder_loc (ball 0 1) u a ∧
        ∀ r : ℝ, 0 < r → r < 1 →
          excess (ball 0 r) u ≤ ENNReal.ofReal (H * r ^ (1 + a)) *
            eLpNorm u ⊤ (volume.restrict (ball 0 1)) := by
  let t (s : Ioo (0 : ℝ) 1) : Ioo (0 : ℝ) 1 :=
    ⟨(1 + s.val) / 2, by constructor <;> linarith only [s.property.1, s.property.2]⟩
  have hst (s) : s.val < (t s).val := by
    dsimp only [t]
    linarith only [s.property.2]
  obtain ⟨H, hH, hbound⟩ := exists_affine_bound_of_second_difference n ha ha'
    (fun s => min (ρ (t s)) ((t s).val - s.val)) (fun s => K (t s))
    (fun s => lt_min (hρ _) (sub_pos.mpr (hst s))) (fun s => hK _)
  refine ⟨H, hH, ?_⟩
  intro u hc hu hinc
  apply hbound u hc hu
  intro s
  exact second_difference_of_holder_increments hpow
    (mul_nonneg (hK (t s)) ENNReal.toReal_nonneg) (hst s) (hinc (t s))

end EndpointFN.Foundation

end
