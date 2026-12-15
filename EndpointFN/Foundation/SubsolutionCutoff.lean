module

public import EndpointFN.Foundation.PerronRhsBasic
public import EndpointFN.Frozen.InFamily
import EndpointFN.Foundation.ClassicalContact
import EndpointFN.Foundation.PerronTest
import EndpointFN.Foundation.PerronTranslation
import EndpointFN.Foundation.Quadratic
import EndpointFN.Foundation.SmoothABP
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-! # A quadratic cutoff and its continuous source

The positive part of a subsolution minus a paraboloid has a lower operator
bound with a continuous weight. This weight is one on the positive branch
and its n-th power is controlled by the original positive part.
-/

public section

open Set Metric Filter MeasureTheory
open scoped ENNReal NNReal

namespace EndpointFN.Foundation

variable {n : ℕ} {l L M a r B : ℝ} {F : Sym n → ℝ} {U : Set (Point n)}
  {z : Point n → ℝ} {x : Point n}

/-- Only where the cutoff is positive must the source pay the full cost of
the quadratic. At all other points the constant zero supplies a lower support. -/
theorem ordinary_subsolution_rhs_quadratic_cutoff (hl : 0 ≤ l) (hL : 0 ≤ L)
    (hF : in_family l L F) (hz : ordinary_subsolution F U z)
    (x : Point n) (ha : 0 ≤ a) (hM : 0 < M) :
    ordinary_subsolution_rhs F U
      (fun t => max (z t + (-a * ‖t - x‖ ^ 2 + -(M / 2))) 0)
      (fun t => -(L * (2 * a * n) * min 1 (2 * max (z t) 0 / M))) := by
  let ψ := fun t : Point n => -a * ‖t - x‖ ^ 2 + -(M / 2)
  have hψ : ContDiff ℝ 2 ψ :=
    (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)).add contDiff_const
  have hJ (t) : has_hessian ψ t ((2 * -a) • (1 : Sym n)) := by
    apply has_hessian_add_const
    simpa only [sub_add_cancel] using has_hessian_translate (has_hessian_quadratic (-a) (t - x)) x
  let W := fun t => max (z t + ψ t) 0
  refine ⟨hz.1, (hz.2.1.add hψ.continuous.continuousOn).sup continuousOn_const, ?_⟩
  intro y hy v hv H hH hm
  by_cases hp : 0 < z y + ψ y
  · have hlevel : 1 ≤ 2 * max (z y) 0 / M := by
      unfold ψ at hp
      apply (le_div_iff₀ hM).mpr
      linarith only [hp, mul_nonneg ha (sq_nonneg ‖y - x‖), le_max_left (z y) 0]
    change -(L * (2 * a * n) * min 1 (2 * max (z y) 0 / M)) ≤ F H
    rw [min_eq_left hlevel, mul_one]
    have htest : IsLocalMaxOn (z - (v - ψ)) U y := by
      filter_upwards [hm] with t ht
      change W t - v t ≤ W y - v y at ht
      change z t - (v t - ψ t) ≤ z y - (v y - ψ y)
      unfold W at ht
      rw [max_eq_left hp.le] at ht
      linarith only [ht, le_max_left (z t + ψ t) 0]
    have hpos := hz.2.2 y hy (v - ψ) (hv.sub hψ.contDiffAt) _
      (has_hessian_sub hH (hJ y)) htest
    rw [mul_neg, neg_smul, sub_neg_eq_add] at hpos
    linarith only [hpos, elliptic_add_identity_le hF.1 H (show 0 ≤ 2 * a by positivity)]
  · have hzero : has_hessian (fun _ : Point n => (0 : ℝ)) y 0 := by
      simpa only [mul_zero, zero_smul, zero_mul] using has_hessian_quadratic 0 y
    have htest : IsLocalMax ((fun _ : Point n => (0 : ℝ)) - v) y := by
      filter_upwards [hm.isLocalMax (hz.1.mem_nhds hy)] with t ht
      change W t - v t ≤ W y - v y at ht
      unfold W at ht
      rw [max_eq_right (le_of_not_gt hp)] at ht
      exact (sub_le_sub (le_max_right _ _) le_rfl).trans ht
    have hpos := (elliptic_contact hF.1 hl hzero hH).1 htest
    rw [hF.2] at hpos
    exact le_trans (neg_nonpos.mpr (by positivity)) hpos

/-- The n-th power of the real norm equals the integral of the n-th power
for a nonnegative measurable function on the ball. -/
theorem eLpNorm_toReal_pow_eq_integral_ball (hn : 0 < n)
    (hz : ContinuousOn z (ball x r)) (hnonneg : ∀ t, 0 ≤ z t) :
    (eLpNorm z (ENNReal.ofReal (n : ℝ)) (volume.restrict (ball x r))).toReal ^ n =
      ∫ t in ball x r, z t ^ n := by
  have he := eLpNorm_nnreal_pow_eq_lintegral (p := (n : ℝ≥0))
    (Nat.cast_ne_zero.mpr hn.ne') (hz.aestronglyMeasurable (μ := volume) measurableSet_ball)
  simp only [ENNReal.coe_natCast, NNReal.coe_natCast, ENNReal.rpow_natCast] at he
  have hp : ContinuousOn (fun t => z t ^ n) (ball x r) := hz.pow n
  rw [ENNReal.ofReal_natCast, ← ENNReal.toReal_pow, he,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun t => pow_nonneg (hnonneg t) n))
      (hp.aestronglyMeasurable measurableSet_ball)]
  congr 1
  apply lintegral_congr
  intro t
  rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hnonneg t), ENNReal.ofReal_pow (hnonneg t)]

/-- The capped source gives an L¹ estimate after raising the ABP inequality
to the power n. The factor M is kept on the left for cancellation. -/
theorem capped_source_norm_pow_le (hn : 0 < n) (hz : ContinuousOn z (closedBall x r))
    (hB : 0 ≤ B) (hM : 0 < M) :
    let g := fun t => -(B * min 1 (2 * max (z t) 0 / M))
    M * (eLpNorm (fun t => max (-g t) 0) (ENNReal.ofReal (n : ℝ))
      (volume.restrict (ball x r))).toReal ^ n ≤
      B ^ n * (2 * ∫ t in ball x r, max (z t) 0) := by
  intro g
  let s := fun t => min 1 (2 * max (z t) 0 / M)
  let f := fun t => max (-g t) 0
  have hs (t) : 0 ≤ s t := by unfold s; positivity
  have hf (t) : f t = B * s t := by
    change max (- -(B * s t)) 0 = _
    rw [neg_neg, max_eq_left (mul_nonneg hB (hs t))]
  have hc : ContinuousOn f (closedBall x r) := by
    unfold f g
    fun_prop
  have hl : ContinuousOn (fun t => M * f t ^ n) (closedBall x r) := continuousOn_const.mul (hc.pow n)
  have hr : ContinuousOn (fun t => B ^ n * (2 * max (z t) 0)) (closedBall x r) :=
    continuousOn_const.mul (continuousOn_const.mul (hz.sup continuousOn_const))
  rw [eLpNorm_toReal_pow_eq_integral_ball hn (hc.mono ball_subset_closedBall)
    (fun _ => le_max_right _ _), ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  apply setIntegral_mono_on
    ((hl.integrableOn_compact (isCompact_closedBall x r)).mono_set ball_subset_closedBall)
    ((hr.integrableOn_compact (isCompact_closedBall x r)).mono_set ball_subset_closedBall)
    measurableSet_ball
  intro t _
  have hsn : s t ^ n ≤ 2 * max (z t) 0 / M :=
    (pow_le_of_le_one (hs t) (min_le_left _ _) hn.ne').trans (min_le_right _ _)
  change M * f t ^ n ≤ _
  rw [hf, mul_pow, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by rwa [mul_comm, ← le_div_iff₀ hM]) (pow_nonneg hB n)

end EndpointFN.Foundation

end
