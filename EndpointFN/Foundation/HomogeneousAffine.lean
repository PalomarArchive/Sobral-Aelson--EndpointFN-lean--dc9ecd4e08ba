module

public import EndpointFN.Frozen.Excess
public import EndpointFN.Frozen.HomogeneousSolution
import EndpointFN.Analysis.Excess
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From interior gradient control to affine excess

For §2, the first-order mean value inequality on a small ball
controls the error of the tangent plane. For larger radii the zero competitor suffices.
The argument starts from a quantitative gradient estimate and does not establish
the interior regularity theorem cited in Theorem 2.2.
-/

public section

open Metric MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace EndpointFN.Foundation

variable {n : ℕ} {h : Point n → ℝ}

/-- A bounded ordinary solution belongs to L∞ on its open domain. -/
theorem memLp_top_of_bounded_homogeneous_solution {U : Set (Point n)} {G : Sym n → ℝ}
    (hb : ∃ M : ℝ, ∀ x ∈ U, |h x| ≤ M) (hu : homogeneous_solution G U h) :
    MemLp h ⊤ (volume.restrict U) := by
  obtain ⟨M, hM⟩ := hb
  refine memLp_top_of_bound (hu.2.1.aestronglyMeasurable hu.1.measurableSet) M ?_
  filter_upwards [ae_restrict_mem hu.1.measurableSet] with x hx
  exact (Real.norm_eq_abs (h x)).trans_le (hM x hx)

/-- A gradient oscillation bound around the center controls the error of a single affine
competitor on the entire open ball. -/
theorem excess_le_of_gradient_oscillation {y : Point n} {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hd : ∀ z ∈ ball y r, DifferentiableAt ℝ h z)
    (hg : ∀ z ∈ ball y r, ‖gradient h z - gradient h y‖ ≤ C) :
    excess (ball y r) h ≤ ENNReal.ofReal (C * r) := by
  have hD : ∀ z ∈ ball y r, ‖fderiv ℝ h z - fderiv ℝ h y‖ ≤ C := by
    intro z hz
    rw [← toDual_gradient, ← toDual_gradient, ← map_sub, LinearIsometryEquiv.norm_map]
    exact hg z hz
  let b := gradient h y
  let c := h y - ⟪b, y⟫
  have hc : ContinuousOn h (ball y r) :=
    fun z hz => (hd z hz).continuousAt.continuousWithinAt
  have ha : Continuous (fun x => c + ⟪b, x⟫) :=
    continuous_const.add (continuous_const.inner continuous_id)
  have hec : ContinuousOn (fun x => h x - (c + ⟪b, x⟫)) (ball y r) := hc.sub ha.continuousOn
  unfold excess
  refine iInf_le_of_le c (iInf_le_of_le b ?_)
  rw [eLpNorm_exponent_top (hec.aestronglyMeasurable measurableSet_ball)]
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  have hm := (convex_ball y r).norm_image_sub_le_of_norm_fderiv_le' hd hD (mem_ball_self hr) hx
  have he : c + ⟪b, x⟫ = h y + ⟪gradient h y, x - y⟫ := by
    rw [inner_sub_right]
    dsimp only [c, b]
    ring
  rw [he, sub_add_eq_sub_sub, inner_gradient_left]
  have hxy : ‖x - y‖ ≤ r := by simpa only [dist_eq_norm] using (mem_ball.mp hx).le
  exact hm.trans (mul_le_mul_of_nonneg_left hxy hC)

/-- On scales from one half up to one, the zero competitor costs at most four
times the desired power of the radius. -/
private theorem one_le_mul_rpow_of_half_le {a H r : ℝ} (ha : a < 1) (hH : 4 ≤ H)
    (hr : 1 / 2 ≤ r) (hr' : r < 1) : 1 ≤ H * r ^ (1 + a) := by
  have hp : 0 < r := lt_of_lt_of_le (by norm_num) hr
  have hpow := Real.rpow_le_rpow_of_exponent_ge hp hr'.le (show 1 + a ≤ 2 by linarith)
  rw [Real.rpow_two] at hpow
  calc
    1 ≤ 4 * r ^ 2 := by nlinarith [mul_self_le_mul_self (by norm_num) hr]
    _ ≤ H * r ^ (1 + a) := mul_le_mul hH hpow (sq_nonneg _) (by linarith)

/-- The same exponent and one structural constant suffice for every function and radius.
The quantitative Hölder bound is needed only on the half ball. -/
theorem exists_homogeneous_affine_bound (n : ℕ) {a K : ℝ}
    (ha : 0 < a) (ha' : a < 1) (hK : 0 ≤ K) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ h : Point n → ℝ,
      eLpNorm h ⊤ (volume.restrict (ball 0 1)) < ⊤ →
      (∀ x ∈ ball (0 : Point n) 1, DifferentiableAt ℝ h x) →
      (∀ x ∈ ball (0 : Point n) (1 / 2), ∀ z ∈ ball (0 : Point n) (1 / 2),
        ‖gradient h x - gradient h z‖ ≤
          K * (eLpNorm h ⊤ (volume.restrict (ball 0 1))).toReal * dist x z ^ a) →
      ∀ r : ℝ, 0 < r → r < 1 →
        excess (ball 0 r) h ≤ ENNReal.ofReal (H * r ^ (1 + a)) *
          eLpNorm h ⊤ (volume.restrict (ball 0 1)) := by
  refine ⟨max K 4, le_max_of_le_right (by norm_num), ?_⟩
  intro h hfin hd hg r hr hr'
  have hsub := ball_subset_ball (x := (0 : Point n)) hr'.le
  rcases le_total r (1 / 2) with hsmall | hlarge
  · let N := (eLpNorm h ⊤ (volume.restrict (ball 0 1))).toReal
    have hN : 0 ≤ N := ENNReal.toReal_nonneg
    have hKN := mul_nonneg hK hN
    have hpow := Real.rpow_nonneg hr.le a
    have hosc : ∀ x ∈ ball (0 : Point n) r,
        ‖gradient h x - gradient h 0‖ ≤ K * N * r ^ a := by
      intro x hx
      have hx' := ball_subset_ball hsmall hx
      exact (hg x hx' 0 (mem_ball_self (by norm_num))).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (mem_ball.mp hx).le ha.le) hKN)
    refine (excess_le_of_gradient_oscillation hr (mul_nonneg hKN hpow)
      (fun x hx => hd x (hsub hx)) hosc).trans ?_
    have he : K * N * r ^ a * r = K * r ^ (1 + a) * N := by
      rw [Real.rpow_add hr, Real.rpow_one]
      ring
    rw [he, ENNReal.ofReal_mul (mul_nonneg hK (Real.rpow_nonneg hr.le _)),
      ENNReal.ofReal_toReal hfin.ne]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left K 4) (Real.rpow_nonneg hr.le _))) _
  · refine (Analysis.excess_le_eLpNorm_top _ _).trans
      ((eLpNorm_mono_measure h (Measure.restrict_mono_set volume hsub)).trans ?_)
    exact le_mul_of_one_le_left' (ENNReal.one_le_ofReal.mpr
      (one_le_mul_rpow_of_half_le ha' (le_max_right K 4) hlarge hr'))

end EndpointFN.Foundation

end
