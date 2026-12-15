module

public import EndpointFN.Frozen.Point
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Second differences from an integrable Hessian majorant

The integral Taylor formula is used separately on the two segments. Fubini and
translation invariance bound each remainder by the mass of the majorant.
-/

public section

open MeasureTheory Metric Set Filter
open scoped ContDiff

namespace EndpointFN.Foundation

variable {n : ℕ} {u T : Point n → ℝ} {x y : Point n}

/-- Integration of the derivative of u(z(t)) + (1−t)Du(z(t))y. -/
private theorem integral_taylor_segment (hu : ContDiff ℝ ∞ u) (x y : Point n) :
    u (x+y) - u x - fderiv ℝ u x y =
      ∫ t in Ioc (0 : ℝ) 1, (1-t) * fderiv ℝ (fderiv ℝ u) (x + t • y) y y := by
  let z := fun t : ℝ => x + t • y
  let p := fun t => fderiv ℝ u (z t) y
  let q := fun t => fderiv ℝ (fderiv ℝ u) (z t) y y
  have hd : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
  have hz : Continuous z := continuous_const.add (continuous_id.smul continuous_const)
  have hq : Continuous q :=
    (((hd.continuous_fderiv (by simp)).comp hz).clm_apply continuous_const).clm_apply continuous_const
  have hder (t : ℝ) : HasDerivAt (fun s => u (z s) + (1-s) * p s) ((1-t) * q t) t := by
    have hzt : HasDerivAt z y t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const y).const_add x
    have h₁ : HasDerivAt (fun s => u (z s)) (p t) t :=
      (hu.differentiable (by simp) (z t)).hasFDerivAt.comp_hasDerivAt t hzt
    have h₂ : HasDerivAt p (q t) t := by
      have h := ((hd.differentiable (by simp) (z t)).hasFDerivAt.comp_hasDerivAt t hzt).clm_apply
        (hasDerivAt_const t y)
      rw [map_zero, add_zero] at h
      exact h
    have h₃ := h₁.add (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).mul h₂)
    rw [zero_sub, neg_one_mul, add_neg_cancel_left] at h₃
    exact h₃
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
    (((continuous_const.sub continuous_id).mul hq).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one] at hi
  simp only [sub_self, zero_mul, add_zero, sub_zero, one_mul, z, one_smul, zero_smul, p] at hi
  rw [sub_sub]
  exact hi.symm

private theorem integrated_segment_majorant (hT : Continuous T) (hi : Integrable T)
    (hn : ∀ z, 0 ≤ T z) (y : Point n) :
    IntegrableOn (fun x => ∫ t in Ioc (0 : ℝ) 1, T (x + t • y)) (ball 0 (1/2)) ∧
      (∫ x in ball (0 : Point n) (1/2), ∫ t in Ioc (0 : ℝ) 1, T (x + t • y)) ≤ ∫ x, T x := by
  let f := fun (x : Point n) (t : ℝ) => T (x + t • y)
  have hf : Continuous (Function.uncurry f) :=
    hT.comp (continuous_fst.add (continuous_snd.smul continuous_const))
  let μ : Measure (Point n) := volume.restrict (ball 0 (1/2))
  let ν : Measure ℝ := volume.restrict (Ioc 0 1)
  have hj : Integrable (Function.uncurry f) (μ.prod ν) := by
    dsimp only [μ, ν]
    rw [Measure.prod_restrict]
    exact (hf.continuousOn.integrableOn_compact
      ((isCompact_closedBall _ _).prod isCompact_Icc)).mono_set
        (Set.prod_mono ball_subset_closedBall Ioc_subset_Icc_self)
  refine ⟨hj.integral_prod_left, ?_⟩
  change (∫ x, ∫ t, f x t ∂ν ∂μ) ≤ _
  rw [integral_integral_swap hj]
  have hle (t : ℝ) : (∫ x, f x t ∂μ) ≤ ∫ x, T x := by
    have ht : Integrable (fun x => T (x + t • y)) :=
      (measurePreserving_add_right volume _).integrable_comp_of_integrable hi
    exact (setIntegral_le_integral ht (Eventually.of_forall fun x => hn _)).trans_eq
      (integral_add_right_eq_self T _)
  refine (integral_mono hj.integral_prod_right (integrable_const _) hle).trans_eq ?_
  simp only [ν, setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one, sub_zero, one_smul]

private theorem integral_remainder_bound (hu : ContDiff ℝ ∞ u) (hT : Continuous T)
    (hi : Integrable T) (hn : ∀ z, 0 ≤ T z)
    (hd : ∀ z ∈ closedBall (0 : Point n) (5/8), ∀ v : Point n,
      |fderiv ℝ (fderiv ℝ u) z v v| ≤ ‖v‖ ^ 2 * T z)
    (hy : ‖y‖ < 1/8) :
    (∫ x in ball (0 : Point n) (1/2), |u (x+y) - u x - fderiv ℝ u x y|) ≤
      ‖y‖ ^ 2 * ∫ x, T x := by
  obtain ⟨ha, hb⟩ := integrated_segment_majorant hT hi hn y
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (sq_nonneg _))
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
    (ha.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  rw [integral_taylor_segment hu, ← integral_const_mul]
  refine integral_mono_of_nonneg ?_ ?_ ?_ |>.trans' abs_integral_le_integral_abs
  · exact Eventually.of_forall fun _ => abs_nonneg _
  · have hc : Continuous (fun t : ℝ => ‖y‖ ^ 2 * T (x + t • y)) :=
      continuous_const.mul (hT.comp (continuous_const.add (continuous_id.smul continuous_const)))
    exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hm : x + t • y ∈ closedBall (0 : Point n) (5/8) := by
      rw [mem_closedBall_zero_iff]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
      linarith only [mem_ball_zero_iff.mp hx, hy,
        mul_le_mul_of_nonneg_right ht.2 (norm_nonneg y)]
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ ht.1.le)).trans (hd _ hm y)

/-- The two linear terms cancel exactly. Only a local directional bound is needed. -/
theorem integral_second_difference_of_majorant (hu : ContDiff ℝ ∞ u) (hT : Continuous T)
    (hi : Integrable T) (hn : ∀ z, 0 ≤ T z)
    (hd : ∀ z ∈ closedBall (0 : Point n) (5/8), ∀ v : Point n,
      |fderiv ℝ (fderiv ℝ u) z v v| ≤ ‖v‖ ^ 2 * T z)
    (hy : ‖y‖ < 1/8) :
    (∫ x in ball (0 : Point n) (1/2), |u (x+y) + u (x-y) - 2*u x|) ≤
      2 * ‖y‖ ^ 2 * ∫ x, T x := by
  let r := fun (v x : Point n) => u (x+v) - u x - fderiv ℝ u x v
  have hr (v) : IntegrableOn (fun x => |r v x|) (ball (0 : Point n) (1/2)) := by
    have h : Continuous (r v) :=
      ((hu.continuous.comp (continuous_id.add continuous_const)).sub hu.continuous).sub
        ((hu.continuous_fderiv (by simp)).clm_apply continuous_const)
    exact (h.abs.continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have h1 := integral_remainder_bound hu hT hi hn hd hy
  have h2 := integral_remainder_bound hu hT hi hn hd (y := -y) (by rwa [norm_neg])
  rw [norm_neg] at h2
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
    ((hr y).add (hr (-y))) ?_).trans ?_
  · refine Eventually.of_forall fun x => ?_
    have he : u (x+y) + u (x-y) - 2*u x = r y x + r (-y) x := by
      dsimp only [r]
      rw [map_neg, ← sub_eq_add_neg]
      ring
    simp only [he, Pi.add_apply]
    exact abs_add_le _ _
  · simp only [Pi.add_apply]
    rw [integral_add (hr y) (hr (-y)), mul_assoc, two_mul]
    exact add_le_add h1 h2

end EndpointFN.Foundation

end
