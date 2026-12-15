module

public import EndpointFN.Frozen.WeakPartial
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Topology.MetricSpace.Thickening

/-! # Passing a moving difference quotient through a test integral

The family being differenced can itself be a first difference quotient.
Translation moves just the outer difference to the test function. Compact
support leaves both integrals inside the original open ball.
-/

public section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal

namespace EndpointFN.Foundation

variable {n : ℕ} {p r : ℝ} {v w F B : Point n → ℝ}

private theorem difference_transpose {ψ : Point n → ℝ}
    (hc : Continuous ψ) (hs : HasCompactSupport ψ)
    (hu : tsupport ψ ⊆ ball 0 1) {e : Point n} (he : ‖e‖ = 1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ u : Point n → ℝ, Continuous u →
      (∫ x in ball 0 1, (t⁻¹ * (u (x + t • e) - u x)) * ψ x) =
        ∫ x in ball 0 1, u x * (t⁻¹ * (ψ (x + t • (-e)) - ψ x)) := by
  obtain ⟨δ, hδ, hsub⟩ := hs.exists_thickening_subset_open isOpen_ball hu
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht u huc
  have heq : (∫ x in ball 0 1, u (x + t • e) * ψ x) =
      ∫ x in ball 0 1, u x * ψ (x + t • (-e)) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)]
    · rw [← integral_add_right_eq_self _ (t • (-e))]
      simp only [smul_neg, add_assoc, neg_add_cancel, add_zero]
    · have hout : x + t • (-e) ∉ tsupport ψ := by
        intro h
        apply hx
        apply hsub
        refine mem_thickening_iff.mpr ⟨_, h, ?_⟩
        rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg ht.1.le, norm_neg, he, mul_one]
        exact ht.2
      rw [image_eq_zero_of_notMem_tsupport hout, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hu h)), mul_zero]
  have hi {g : Point n → ℝ} (hg : Continuous g) : IntegrableOn g (ball 0 1) :=
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have h1 : IntegrableOn (fun x => u (x + t • e) * ψ x) (ball 0 1) :=
    hi ((huc.comp (continuous_add_const (t • e))).mul hc)
  have h2 : IntegrableOn (fun x => u x * ψ x) (ball 0 1) := hi (huc.mul hc)
  have h3 : IntegrableOn (fun x => u x * ψ (x + t • (-e))) (ball 0 1) :=
    hi (huc.mul (hc.comp (continuous_add_const (t • (-e)))))
  simp_rw [mul_assoc t⁻¹, mul_left_comm _ t⁻¹]
  rw [integral_const_mul, integral_const_mul]
  simp_rw [sub_mul, mul_sub]
  rw [integral_sub h1 h2, integral_sub h3 h2, heq]

/-- The derivative is the limit of outer differences of the moving family.
Both limits use the same parameter. No measurability of w is needed. -/
theorem weak_partial_of_moving_difference {i : Fin n} {e : Point n}
    (he : e = EuclideanSpace.single i 1) (he1 : ‖e‖ = 1)
    (hp : 1 ≤ p) (hr : 0 < r) (hF : MemLp F (ENNReal.ofReal p) (volume.restrict (ball 0 1)))
    (hv : IntegrableOn v (ball 0 1)) (hB : IntegrableOn B (ball 0 1))
    {u : ℝ → Point n → ℝ} (hc : ∀ t, Continuous (u t))
    (hu : ∀ᵐ x ∂volume.restrict (ball 0 1),
      (∀ t ∈ Ioo (0 : ℝ) r, ‖u t x‖ ≤ B x) ∧
      Tendsto (fun t => u t x) (𝓝[>] 0) (𝓝 (v x)))
    (hw : ∀ᵐ x ∂volume.restrict (ball 0 1),
      (∀ t ∈ Ioo (0 : ℝ) r, ‖t⁻¹ * (u t (x + t • e) - u t x)‖ ≤ 10 * F x) ∧
      Tendsto (fun t => t⁻¹ * (u t (x + t • e) - u t x)) (𝓝[>] 0) (𝓝 (w x))) :
    weak_partial (ball 0 1) v w i ∧
    eLpNorm w (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤
      10 * eLpNorm F (ENNReal.ofReal p) (volume.restrict (ball 0 1)) := by
  let μ := volume.restrict (ball (0 : Point n) 1)
  have : IsFiniteMeasure (volume.restrict (ball (0 : Point n) 1)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let Q (t : ℝ) (x : Point n) := t⁻¹ * (u t (x + t • e) - u t x)
  have hQc (t) : Continuous (Q t) :=
    continuous_const.mul (((hc t).comp (continuous_add_const _)).sub (hc t))
  have hwm : AEStronglyMeasurable w μ :=
    aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0 : ℝ)) (f := Q)
      (fun t => (hQc t).aestronglyMeasurable) (hw.mono fun _ hx => hx.2)
  have hwle : ∀ᵐ x ∂μ, ‖w x‖ ≤ 10 * F x := by
    filter_upwards [hw] with x hx
    apply le_of_tendsto hx.2.norm
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht using hx.1 t ht
  have hFi := (hF.const_mul 10).integrable (ENNReal.one_le_ofReal.mpr hp)
  have hwi : IntegrableOn w (ball 0 1) := hFi.mono' hwm hwle
  refine ⟨⟨isOpen_ball, hv.locallyIntegrableOn, hwi.locallyIntegrableOn, ?_⟩, ?_⟩
  · intro ψ hψ hs hsub
    obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hψ.continuous
    obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hψ (by simp)
    have h1 : Tendsto (fun t => ∫ x, Q t x * ψ x ∂μ) (𝓝[>] 0) (𝓝 (∫ x, w x * ψ x ∂μ)) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun x => 10 * F x * C)
      · exact Eventually.of_forall fun t => ((hQc t).mul hψ.continuous).aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhdsGT hr] with t ht
        filter_upwards [hw] with x hx
        rw [norm_mul]
        exact mul_le_mul (hx.1 t ht) (hC x) (norm_nonneg _)
          ((norm_nonneg _).trans (hx.1 t ht))
      · exact hFi.mul_const C
      · filter_upwards [hw] with x hx using hx.2.mul tendsto_const_nhds
    let R (t : ℝ) (x : Point n) := t⁻¹ * (ψ (x + t • (-e)) - ψ x)
    have hR (t : ℝ) (ht : 0 < t) (x : Point n) : ‖R t x‖ ≤ L := by
      unfold R
      rw [norm_mul, norm_inv, Real.norm_of_nonneg ht.le]
      refine (mul_le_mul_of_nonneg_left (hL.norm_sub_le _ _) (inv_pos.mpr ht).le).trans_eq ?_
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le, norm_neg, he1, mul_one,
        mul_comm (L : ℝ), inv_mul_cancel_left₀ ht.ne']
    have h2 : Tendsto (fun t => ∫ x, u t x * R t x ∂μ) (𝓝[>] 0)
        (𝓝 (∫ x, v x * fderiv ℝ ψ x (-e) ∂μ)) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun x => B x * L)
      · refine Eventually.of_forall fun t => ((hc t).mul ?_).aestronglyMeasurable
        exact continuous_const.mul ((hψ.continuous.comp
          (continuous_add_const _)).sub hψ.continuous)
      · filter_upwards [Ioo_mem_nhdsGT hr] with t ht
        filter_upwards [hu] with x hx
        rw [norm_mul]
        exact mul_le_mul (hx.1 t ht) (hR t ht.1 x) (norm_nonneg _)
          ((norm_nonneg _).trans (hx.1 t ht))
      · exact Integrable.mul_const hB _
      · filter_upwards [hu] with x hx
        exact hx.2.mul (((hψ.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt
          (-e)).tendsto_slope_zero_right)
    have heq : (∫ x, w x * ψ x ∂μ) = ∫ x, v x * fderiv ℝ ψ x (-e) ∂μ := by
      apply tendsto_nhds_unique _ h2
      apply h1.congr'
      filter_upwards [difference_transpose hψ.continuous hs hsub he1] with t ht
      exact ht (u t) (hc t)
    simp only [map_neg, mul_neg, integral_neg, he] at heq
    simpa only [neg_neg] using (congrArg Neg.neg heq).symm
  · have hle : ∀ᵐ x ∂μ, ‖w x‖ ≤ ‖((10 : ℝ) • F) x‖ := by
      filter_upwards [hwle] with x hx using hx.trans (Real.le_norm_self _)
    refine (eLpNorm_mono_ae hwm hle).trans_eq ?_
    rw [eLpNorm_const_smul, Real.enorm_of_nonneg (by norm_num : (0 : ℝ) ≤ 10)]
    norm_num [μ]

end EndpointFN.Foundation

end
