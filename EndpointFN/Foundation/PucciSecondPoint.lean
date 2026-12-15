module

public import EndpointFN.Foundation.PucciSecondLower
import EndpointFN.Foundation.PucciSemiconcave
import EndpointFN.Foundation.PucciSimilarity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Interior quadratic second differences for the maximal Pucci equation

The lower bound applies at every nearby center on a ball of half the radius.
After scaling, this is exactly the semiconcavity hypothesis on the negative
solution used to control the other sign.
-/

public section

open Metric Set

namespace EndpointFN.Foundation

variable {n : ℕ} {l L : ℝ}

private theorem restrict_homogeneous_ball {F : Sym n → ℝ} {U V : Set (Point n)}
    {h : Point n → ℝ} (hu : homogeneous_solution F U h) (hV : IsOpen V) (hVU : V ⊆ U) :
    homogeneous_solution F V h := by
  refine ⟨hV, hu.2.1.mono hVU, ?_⟩
  intro y hy v hv H hH
  obtain ⟨h₁, h₂⟩ := hu.2.2 y (hVU hy) v hv H hH
  exact ⟨fun hm => h₁ ((hm.isLocalMax (hV.mem_nhds hy)).isLocalMaxOn U),
    fun hm => h₂ ((hm.isLocalMin (hV.mem_nhds hy)).isLocalMinOn U)⟩

/-- The constant depends only on dimension and the two ellipticity coefficients. -/
theorem exists_pucci_second_diff_bound (hn : 2 ≤ n) (hl : 0 < l) (hlL : l < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Point n) (r : ℝ) (h : Point n → ℝ) (M : ℝ),
      0 < r → 0 ≤ M → homogeneous_solution (pucci L l) (ball x r) h →
      (∀ z ∈ ball x r, |h z| ≤ M) → ∀ y ∈ ball (0 : Point n) (r/8),
        |h (x+y) + h (x-y) - 2*h x| ≤ C * M * ‖y‖ ^ 2 / r ^ 2 := by
  obtain ⟨D, hD, hlow⟩ := exists_pucci_second_diff_lower hn hl hlL
  have hn' : 0 < n := by omega
  have hL := hl.trans hlL
  have hgap := sub_pos.mpr hlL
  refine ⟨8 * ((L+l)/(L-l)) * n * D, by positivity, ?_⟩
  intro x r h M hr hM hh hb y hy
  let T := fun z => x + r • z
  let u := fun z => -h (T z)
  have hdist (z : Point n) : dist (T z) x = r * ‖z‖ := by
    dsimp only [T]
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have hm : MapsTo T (ball 0 1) (ball x r) := by
    intro z hz
    rw [mem_ball, hdist]
    exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.mp hz)
  have hs : ordinary_subsolution (pucci l L) (ball 0 1) u := by
    simpa only [Pi.neg_apply, one_mul, add_zero] using
      ordinary_subsolution_pucci_similarity L l (-h) _ _ x r 1 0
        (ordinary_min_neg_of_pucci_max_solution hh) isOpen_ball hr one_pos hm
  have hu (z) (hz : z ∈ ball (0 : Point n) (1/4)) (v : Point n) (hv : ‖v‖ < 1/16) :
      u (z+v) + u (z-v) - 2*u z ≤ 4*D*M * ‖v‖ ^ 2 := by
    have hdz : dist (T z) x < r * (1/4) := by
      rw [hdist]
      exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hr
    have hsub : ball (T z) (r/2) ⊆ ball x r := by
      intro a ha
      rw [mem_ball]
      linarith only [mem_ball.mp ha, dist_triangle a (T z) x, hdz, hr]
    have hv' : ‖r • v‖ < r/2/8 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      linarith only [mul_lt_mul_of_pos_left hv hr]
    have h₁ := hlow (T z) (r/2) h M (half_pos hr) hM
      (restrict_homogeneous_ball hh isOpen_ball hsub) (fun a ha => hb _ (hsub ha)) (r • v) hv'
    have he : u (z+v) + u (z-v) - 2*u z =
        2*h (T z) - (h (T z + r • v) + h (T z - r • v)) := by
      simp only [u, T, smul_add, smul_sub, ← add_assoc, ← add_sub_assoc]
      ring
    rw [he]
    refine h₁.trans_eq ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    field_simp
    ring
  have hyn : ‖r⁻¹ • y‖ = r⁻¹ * ‖y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  have hy' : ‖r⁻¹ • y‖ < 1/8 := by
    rw [hyn, inv_mul_lt_iff₀ hr]
    linarith only [mem_ball_zero_iff.mp hy]
  have h₁ := second_difference_of_semiconcave_min_subsolution hn' hl hlL hs hu hy'
  have he : u (r⁻¹ • y) + u (-(r⁻¹ • y)) - 2*u 0 =
      -(h (x+y) + h (x-y) - 2*h x) := by
    simp only [u, T, smul_neg, smul_inv_smul₀ hr.ne', smul_zero, add_zero, sub_eq_add_neg]
    ring
  rw [he, abs_neg, hyn] at h₁
  exact h₁.trans_eq (by rw [div_eq_mul_inv _ (r ^ 2), ← inv_pow]; ring)

end EndpointFN.Foundation

end
