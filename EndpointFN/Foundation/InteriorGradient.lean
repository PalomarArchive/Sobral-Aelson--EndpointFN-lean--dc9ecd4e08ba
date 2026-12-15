module

public import EndpointFN.Frozen.InFamily
public import EndpointFN.Frozen.HomogeneousSolution
public import EndpointFN.Frozen.C1HolderLoc
import EndpointFN.Foundation.IncrementIteration
import EndpointFN.Foundation.InteriorHolder
import EndpointFN.Foundation.HomogeneousAffine
import EndpointFN.Foundation.SecondDifferences
import EndpointFN.Analysis.Affine
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Uniform interior gradient regularity for the normalized family

The sublinear steps use half of the available increment exponent. The
last step uses the whole exponent, avoiding a critical difference estimate
at order one. The resulting exponent works on every compact subset.
-/

public section

open Set Metric MeasureTheory
open scoped ENNReal

namespace EndpointFN.Foundation

variable {n : ℕ} {l L : ℝ}

/-- A common superlinear exponent and uniform constants on each inner ball. -/
theorem exists_interior_second_differences (hn : 2 ≤ n) (hl : 0 < l) (hlL : l ≤ L) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ t : ℝ, 0 < t → t < 1 →
      ∃ ρ K : ℝ, 0 < ρ ∧ 0 ≤ K ∧
        ∀ G : Sym n → ℝ, in_family l L G → ∀ u : Point n → ℝ,
          homogeneous_solution G (ball 0 1) u →
          ∀ M : ℝ, 0 ≤ M → (∀ z ∈ ball 0 1, |u z| ≤ M) →
          ∀ x ∈ ball 0 t, ∀ v : Point n, ‖v‖ < ρ →
            |u (x + v) + u (x - v) - 2*u x| ≤ K * M * ‖v‖^(1+α) := by
  obtain ⟨γ, K, hg, hg', hK, hks⟩ := exists_pucci_holder_estimate n l L hn hl hlL
  obtain ⟨m, hm, hm'⟩ := exists_sublinear_multiple hg
  have hn' : 0 < n := by omega
  have hf := firstDifferenceBound_multiple hn' hl hlL hK hks
    (half_pos hg) (half_lt_self hg).le m hm
  let α := (m : ℝ)*(γ/2) + γ - 1
  have ha : 0 < α := sub_pos.mpr hm'
  refine ⟨α, ha, by unfold α; linarith only [hm, hg'], ?_⟩
  intro t ht ht'
  obtain ⟨ρ, C, hρ, _, hC, h⟩ := improved_second_difference hn' hl hlL hK hks le_rfl hf ht ht'
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro G hG u hu M hmM hM x hx v hv
  rcases eq_or_ne v 0 with rfl | hv'
  · rw [add_zero, sub_zero, two_mul, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg hC hmM) (Real.rpow_nonneg (norm_nonneg _) _)
  have hdist : dist (x-v) x = ‖v‖ := by rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
  have he := h G hG u hu M hmM hM x hx v (norm_pos_iff.mpr hv') hv (x-v) hdist
  rw [sub_add_cancel, ← show 1+α = (m : ℝ)*(γ/2) + γ by unfold α; ring] at he
  rw [← abs_neg]
  convert he using 2
  ring

/-- The analytic input in Theorem 2.2, with all constants fixed before G and h. -/
theorem homogeneous_gradient_bound (n : ℕ) (l L : ℝ) (hn : 2 ≤ n) (hl : 0 < l) (hlL : l ≤ L) :
    ∃ α K : ℝ, 0 < α ∧ α < 1 ∧ 0 < K ∧
      ∀ G : Sym n → ℝ, in_family l L G →
      ∀ h : Point n → ℝ, (∃ M : ℝ, ∀ x ∈ ball (0 : Point n) 1, |h x| ≤ M) →
        homogeneous_solution G (ball 0 1) h →
        c1_holder_loc (ball 0 1) h α ∧
        ∀ x ∈ ball (0 : Point n) (1/2), ∀ z ∈ ball (0 : Point n) (1/2),
          ‖gradient h x - gradient h z‖ ≤
            K * (eLpNorm h ⊤ (volume.restrict (ball 0 1))).toReal * dist x z ^ α := by
  obtain ⟨α, ha, ha', hsecond⟩ := exists_interior_second_differences hn hl hlL
  obtain ⟨ρ, D, hr, hD, h₃⟩ := hsecond (3/4) (by norm_num) (by norm_num)
  obtain ⟨C, _, hgrad⟩ := exists_gradient_holder_on_ball_of_second_difference ha hD
    (by norm_num : (1 : ℝ)/2 < 3/4) (by norm_num) hr
  refine ⟨α, max C 1, ha, ha', lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  intro G hG h hb hu
  have hmem := memLp_top_of_bounded_homogeneous_solution hb hu
  let N := (eLpNorm h ⊤ (volume.restrict (ball 0 1))).toReal
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hbd : ∀ z ∈ ball 0 1, |h z| ≤ N := by
    apply EndpointFN.Analysis.abs_le_of_eLpNorm_top isOpen_ball hu.2.1 hN
    rw [ENNReal.ofReal_toReal hmem.eLpNorm_lt_top.ne]
  constructor
  · apply c1_holder_loc_of_second_difference ha hu.2.1 hmem
    intro t ht ht'
    obtain ⟨δ, K, hd, hK, h⟩ := hsecond t ht ht'
    exact ⟨δ, K*N, hd, mul_nonneg hK hN, h G hG _ hu N hN hbd⟩
  · intro x hx z hz
    have he := (hgrad n h hu.2.1 hmem (h₃ G hG h hu N hN hbd)).2 x hx z hz
    exact he.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hN) (Real.rpow_nonneg dist_nonneg _))

end EndpointFN.Foundation
end
