module

public import EndpointFN.Frozen.HasHessian
import EndpointFN.Foundation.Hessian
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Positivity of the radial first variation

Integrate the radial derivative against the positive part of one quarter
minus squared radius. Its primitive in the squared-radius variable vanishes
off the half ball, so coordinate integration by parts has no boundary term.
-/

public section

open Metric MeasureTheory Set Filter
open scoped ContDiff Topology RealInnerProductSpace

namespace EndpointFN.Foundation

variable {n : ℕ}

/-- A fixed nonnegative averaging kernel supported on the closed half ball. -/
@[expose] noncomputable def radialWeight (z : Point n) : ℝ := max (1/4 - ‖z‖ ^ 2) 0

theorem continuous_radialWeight : Continuous (radialWeight (n := n)) :=
  (continuous_const.sub (continuous_norm.pow 2)).sup continuous_const

theorem radialWeight_nonneg (z : Point n) : 0 ≤ radialWeight z := le_max_right _ _

theorem radialWeight_lower {z : Point n} (hz : z ∈ ball (0 : Point n) (1/4)) :
    1/8 ≤ radialWeight z := by
  apply le_trans _ (le_max_left _ _)
  linarith only [pow_le_pow_left₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le 2]

private noncomputable def primitiveWeight (t : ℝ) := ∫ s in (0 : ℝ)..t, max s 0

private theorem primitiveWeight_deriv (t : ℝ) :
    HasDerivAt primitiveWeight (max t 0) t := by
  have hc : Continuous (fun s : ℝ => max s 0) := continuous_id.sup continuous_const
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private theorem primitiveWeight_zero {t : ℝ} (ht : t ≤ 0) : primitiveWeight t = 0 := by
  unfold primitiveWeight
  refine (intervalIntegral.integral_congr ?_).trans intervalIntegral.integral_zero
  intro s hs
  rw [uIcc_of_ge ht] at hs
  exact max_eq_right hs.2

private noncomputable def radialPotential (z : Point n) := primitiveWeight (1/4 - ‖z‖ ^ 2)

private theorem radialPotential_nonneg (z : Point n) : 0 ≤ radialPotential z := by
  rcases le_total 0 (1/4 - ‖z‖ ^ 2) with hz | hz
  · exact intervalIntegral.integral_nonneg hz fun _ _ => le_max_right _ _
  · exact (primitiveWeight_zero hz).ge

private theorem radial_vanish (z : Point n) (hz : z ∉ closedBall (0 : Point n) (1/2)) :
    radialWeight z = 0 ∧ radialPotential z = 0 := by
  have h := not_le.mp (mt mem_closedBall_zero_iff.mpr hz)
  have he : 1/4 - ‖z‖ ^ 2 ≤ 0 := by
    linarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/2) h.le 2]
  exact ⟨max_eq_right he, primitiveWeight_zero he⟩

private theorem radialPotential_hasFDerivAt (z : Point n) :
    HasFDerivAt radialPotential
      (radialWeight z • (-((2 : ℕ) • (innerSL ℝ z) : Point n →L[ℝ] ℝ))) z := by
  have h : DifferentiableAt ℝ (fun y : Point n => ‖y‖ ^ 2) z :=
    differentiableAt_id.norm_sq ℝ
  have hd := h.hasFDerivAt.const_sub (1/4)
  rw [fderiv_norm_sq_apply] at hd
  exact (primitiveWeight_deriv (1/4 - ‖z‖ ^ 2)).comp_hasFDerivAt z hd

private theorem radialPotential_fderiv (z : Point n) (i : Fin n) :
    fderiv ℝ radialPotential z (EuclideanSpace.single i 1) =
      -2 * (radialWeight z * z i) := by
  rw [(radialPotential_hasFDerivAt z).fderiv]
  simp only [smul_apply, smul_eq_mul, neg_apply, two_smul, add_apply, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial]
  ring

private theorem continuous_radialPotential : Continuous (radialPotential (n := n)) :=
  continuous_iff_continuousAt.mpr fun z => (radialPotential_hasFDerivAt z).continuousAt

private theorem compact_radialPotential : HasCompactSupport (radialPotential (n := n)) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (1/2))
    fun z hz => by_contradiction fun he => hz (radial_vanish z he).2

private theorem compact_radialWeight : HasCompactSupport (radialWeight (n := n)) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (1/2))
    fun z hz => by_contradiction fun he => hz (radial_vanish z he).1

private theorem integral_radial_coordinate {w : Point n → ℝ} (hw : ContDiff ℝ ∞ w)
    (i : Fin n) :
    (∫ z, radialWeight z * (z i * w z)) =
      (∫ z, fderiv ℝ w z (EuclideanSpace.single i 1) * radialPotential z) / 2 := by
  let e : Point n := EuclideanSpace.single i 1
  have hc : Continuous (fun z : Point n => fderiv ℝ radialPotential z e) := by
    simp_rw [show ∀ z, fderiv ℝ radialPotential z e = -2 * (radialWeight z * z i)
      from fun z => radialPotential_fderiv z i]
    exact continuous_const.mul (continuous_radialWeight.mul (EuclideanSpace.proj i).continuous)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := w) (g := radialPotential) (v := e)
    ((((hw.continuous_fderiv (by simp)).clm_apply continuous_const).mul
      continuous_radialPotential).integrable_of_hasCompactSupport compact_radialPotential.mul_left)
    ((hw.continuous.mul hc).integrable_of_hasCompactSupport
      (compact_radialPotential.fderiv_apply ℝ e).mul_left)
    ((hw.continuous.mul continuous_radialPotential).integrable_of_hasCompactSupport
      compact_radialPotential.mul_left)
    (fun z _ => hw.differentiable (by simp) z)
    (fun z _ => (radialPotential_hasFDerivAt z).differentiableAt)
  have he (z : Point n) : w z * fderiv ℝ radialPotential z e =
      -2 * (radialWeight z * (z i * w z)) := by
    unfold e
    rw [radialPotential_fderiv]
    ring
  simp_rw [he] at h
  rw [integral_const_mul] at h
  unfold e at h
  linarith only [h]

/-- The derivative of the radial average has the sign of the Laplacian.
Nonnegativity of the trace is needed only at points sampled by the dilation. -/
theorem radial_variation_nonneg {u : Point n → ℝ} (hu : ContDiff ℝ ∞ u)
    {t : ℝ} (ht : 0 ≤ t)
    (htr : ∀ z ∈ closedBall (0 : Point n) (1/2), ∃ H : Sym n,
      has_hessian u (t • z) H ∧ 0 ≤ H.val.trace) :
    0 ≤ ∫ z in closedBall (0 : Point n) (1/2), radialWeight z * fderiv ℝ u (t • z) z := by
  let e : Fin n → Point n := fun i => EuclideanSpace.single i 1
  let d := fun (i : Fin n) (x : Point n) => fderiv ℝ u x (e i)
  let w := fun i (z : Point n) => d i (t • z)
  have hD (i) : ContDiff ℝ ∞ (d i) :=
    (hu.fderiv_right (by simp)).clm_apply contDiff_const
  have hw (i) : ContDiff ℝ ∞ (w i) := (hD i).comp (contDiff_id.const_smul t)
  let E := fun (i : Fin n) (z : Point n) => fderiv ℝ (w i) z (e i) * radialPotential z
  let A := fun (i : Fin n) (z : Point n) => radialWeight z * (z i * w i z)
  have hE (i) : Integrable (E i) :=
    ((((hw i).continuous_fderiv (by simp)).clm_apply continuous_const).mul
      continuous_radialPotential).integrable_of_hasCompactSupport compact_radialPotential.mul_left
  have hA (i) : Integrable (A i) :=
    (continuous_radialWeight.mul ((EuclideanSpace.proj i).continuous.mul
      (hw i).continuous)).integrable_of_hasCompactSupport compact_radialWeight.mul_right
  have hs (z : Point n) : radialWeight z * fderiv ℝ u (t • z) z = ∑ i, A i z := by
    have hex : (∑ i, z i • e i) = z := by
      simpa only [e, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
        (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr z
    calc
      _ = radialWeight z * fderiv ℝ u (t • z) (∑ i, z i • e i) := by rw [hex]
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, A, w, d]
  have hpos (z : Point n) : 0 ≤ ∑ i, E i z := by
    by_cases hz : z ∈ closedBall (0 : Point n) (1/2)
    · obtain ⟨H, hH, hp⟩ := htr z hz
      have he (i) : fderiv ℝ (w i) z (e i) = t * H.val i i := by
        unfold w
        rw [fderiv_comp_smul, smul_apply, smul_eq_mul]
        exact congrArg (t * ·) (fderiv_single_fderiv_single_eq hH i i)
      simp only [E, he, ← Finset.sum_mul, ← Finset.mul_sum]
      exact mul_nonneg (mul_nonneg ht hp) (radialPotential_nonneg z)
    · simp only [E, (radial_vanish z hz).2, mul_zero, Finset.sum_const_zero, le_refl]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
    rw [(radial_vanish z hz).1, zero_mul])]
  simp_rw [hs]
  rw [integral_finsetSum _ (fun i _ => hA i)]
  have he (i) : (∫ z, A i z) = (∫ z, E i z) / 2 := integral_radial_coordinate (hw i) i
  simp_rw [he]
  rw [← Finset.sum_div, ← integral_finsetSum _ (fun i _ => hE i)]
  exact div_nonneg (integral_nonneg hpos) (by norm_num)

end EndpointFN.Foundation

end
