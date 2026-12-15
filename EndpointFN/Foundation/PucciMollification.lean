module

public import EndpointFN.Foundation.PucciAverage
import EndpointFN.Foundation.RhsComparison
import EndpointFN.Foundation.CutoffProduct
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Linarith

/-! # Mollifying subsolutions of the minimal Pucci inequality

On the inner ball, translations by vectors in the support of the mollifier
stay in the region where the cutoff agrees with the original function.
Averaging in the space of continuous functions preserves the viscosity tests.
-/

public section

open MeasureTheory Metric Set Filter ContinuousLinearMap
open scoped ContDiff

namespace EndpointFN.Foundation

variable {n : ℕ} {l L ε : ℝ} {u v : Point n → ℝ}

private theorem normed_convolution_pucci_min (hn : 0 < n) (hl : 0 < l) (hlL : l ≤ L)
    (hu : ordinary_subsolution (pucci l L) (ball 0 1) u)
    (hv : Continuous v) (he : EqOn v u (closedBall 0 (7/8)))
    (φ : ContDiffBump (0 : Point n)) (hφ : φ.rOut ≤ 1 / 8) :
    ordinary_subsolution (pucci l L) (ball 0 (3/4))
      (convolution (φ.normed volume) v (lsmul ℝ ℝ) volume) ∧
    ∃ μ : Measure (Point n), IsProbabilityMeasure μ ∧ (∀ᵐ z ∂μ, ‖z‖ < 1/8) ∧
      ∀ x ∈ closedBall (0 : Point n) (3/4), Integrable (fun z => u (x-z)) μ ∧
        convolution (φ.normed volume) v (lsmul ℝ ℝ) volume x = ∫ z, u (x-z) ∂μ := by
  let K := closedBall (0 : Point n) (3 / 4)
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let T : Point n → C(K, ℝ) :=
    fun z => ⟨fun x => v (x.val - z), hv.comp (continuous_subtype_val.sub continuous_const)⟩
  have hT : Continuous T :=
    ContinuousMap.continuous_of_continuous_uncurry _ (hv.comp
      ((continuous_subtype_val.comp continuous_snd).sub continuous_fst))
  let η := φ.normed volume
  let μ : Measure (Point n) := volume.withDensity (fun z => ENNReal.ofReal (η z))
  let : IsProbabilityMeasure μ := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal φ.integrable_normed
        (Eventually.of_forall φ.nonneg_normed), φ.integral_normed, ENNReal.ofReal_one]
  have hη : Measurable (fun z => ENNReal.ofReal (η z)) :=
    φ.continuous_normed.measurable.ennreal_ofReal
  have hfin : ∀ᵐ z ∂volume, ENNReal.ofReal (η z) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hreal (z) : (ENNReal.ofReal (η z)).toReal = η z :=
    ENNReal.toReal_ofReal (φ.nonneg_normed z)
  have hi : Integrable T μ := by
    apply (integrable_withDensity_iff_integrable_smul' hη hfin).mpr
    simp only [hreal]
    exact (φ.continuous_normed.smul hT).integrable_of_hasCompactSupport
      (φ.hasCompactSupport_normed.smul_right (f' := T))
  have hnearμ : ∀ᵐ z ∂μ, ‖z‖ < 1/8 := by
    apply (ae_withDensity_iff hη).mpr
    refine Eventually.of_forall fun z hz => ?_
    have hz' : z ∈ Function.support η := by
      intro h
      exact hz (by rw [h, ENNReal.ofReal_zero])
    exact (mem_ball_zero_iff.mp (φ.support_normed_eq.subset hz')).trans_le hφ
  have hvalue (x : Point n) : convolution (φ.normed volume) v (lsmul ℝ ℝ) volume x =
      ∫ z, v (x-z) ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul hη hfin]
    simp only [hreal]
    rfl
  refine ⟨ordinary_subsolution_pucci_min_average hl hlL
    (fun _ _ => ordinary_subsolution_min_add hn hl hlL)
    (K := K) ball_subset_closedBall hi ?_ ?_ ?_, μ, inferInstance, hnearμ, ?_⟩
  · filter_upwards [hnearμ] with z hzn
    have hnear (x : Point n) (hx : x ∈ ball 0 (3/4)) : ‖x-z‖ < 7/8 := by
      linarith only [norm_sub_le x z, mem_ball_zero_iff.mp hx, hzn]
    have hm : MapsTo (fun y => -z + (1 : ℝ) • y) (ball 0 (3/4)) (ball 0 1) := by
      intro x hx
      simp only [one_smul, neg_add_eq_sub, mem_ball_zero_iff]
      exact (hnear x hx).trans (by norm_num)
    refine ⟨fun y => u (y-z), ?_, fun x hx =>
      he (mem_closedBall_zero_iff.mpr (hnear x hx).le)⟩
    simpa only [one_smul, one_mul, add_zero, neg_add_eq_sub] using
      ordinary_subsolution_pucci_similarity L l u _ _ (-z) 1 1 0 hu isOpen_ball one_pos one_pos hm
  · exact (φ.hasCompactSupport_normed.continuous_convolution_left (lsmul ℝ ℝ)
      φ.continuous_normed hv.locallyIntegrable).continuousOn
  · exact fun x _ => hvalue x
  · intro x hx
    have hi' : Integrable (fun z => v (x-z)) μ := by
      apply (integrable_withDensity_iff_integrable_smul' hη hfin).mpr
      simp only [hreal]
      have hc : Continuous (fun z => η z • v (x-z)) :=
        φ.continuous_normed.smul (hv.comp (continuous_const.sub continuous_id))
      exact hc.integrable_of_hasCompactSupport
        (φ.hasCompactSupport_normed.smul_right (f' := fun z => v (x-z)))
    have he' : (fun z => v (x-z)) =ᵐ[μ] (fun z => u (x-z)) := by
      filter_upwards [hnearμ] with z hz
      exact he (mem_closedBall_zero_iff.mpr (by
        linarith only [mem_closedBall_zero_iff.mp hx, hz, norm_sub_le x z]))
    exact ⟨hi'.congr he', (hvalue x).trans (integral_congr_ae he')⟩

/-- A smooth subsolution represented by a probability average of small translations. -/
theorem exists_smooth_pucci_min_average (hn : 0 < n) (hl : 0 < l) (hlL : l ≤ L)
    (hu : ordinary_subsolution (pucci l L) (ball 0 1) u) (hε : 0 < ε) :
    ∃ w : Point n → ℝ, ContDiff ℝ ∞ w ∧
      ordinary_subsolution (pucci l L) (ball 0 (3/4)) w ∧
      (∀ x ∈ closedBall (0 : Point n) (3/4), |w x - u x| ≤ ε) ∧
      ∃ μ : Measure (Point n), IsProbabilityMeasure μ ∧ (∀ᵐ z ∂μ, ‖z‖ < 1/8) ∧
        ∀ x ∈ closedBall (0 : Point n) (3/4), Integrable (fun z => u (x-z)) μ ∧
          w x = ∫ z, u (x-z) ∂μ := by
  let χ : ContDiffBump (0 : Point n) := ⟨7/8, 15/16, by norm_num, by norm_num⟩
  let v := fun y => u y * χ y
  have hv : Continuous v := continuous_mul_cutoff isOpen_ball hu.2.1 χ.continuous
    (by rw [χ.tsupport_eq]; exact closedBall_subset_ball (by norm_num [χ]))
  have he : EqOn v u (closedBall 0 (7/8)) := fun x hx => by
    dsimp only [v]
    rw [χ.one_of_mem_closedBall hx, mul_one]
  obtain ⟨δ, hδ, hosc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : Point n) (7/8)).uniformContinuousOn_of_continuous hv.continuousOn)
    ε hε
  let ρ := min δ (1/8)
  have hρ : 0 < ρ := lt_min hδ (by norm_num)
  let φ : ContDiffBump (0 : Point n) := ⟨ρ/2, ρ, half_pos hρ, half_lt_self hρ⟩
  have hs := normed_convolution_pucci_min hn hl hlL hu hv he φ (min_le_right _ _)
  refine ⟨_, φ.hasCompactSupport_normed.contDiff_convolution_left _
      φ.contDiff_normed hv.locallyIntegrable, hs.1, ?_, hs.2⟩
  intro x hx
  have hx' : x ∈ closedBall (0 : Point n) (7/8) := closedBall_subset_closedBall (by norm_num) hx
  rw [← he hx', ← Real.dist_eq]
  apply φ.dist_normed_convolution_le hv.aestronglyMeasurable
  intro y hy
  obtain ⟨hyδ, hyρ⟩ := lt_min_iff.mp (show dist y x < min δ (1/8) from hy)
  have hy' : y ∈ closedBall (0 : Point n) (7/8) := by
    rw [mem_closedBall]
    linarith only [dist_triangle y x (0 : Point n), hyρ, mem_closedBall.mp hx]
  exact (hosc y hy' x hx' hyδ).le

/-- Uniform approximation on the closed three-quarter ball by global smooth
functions satisfying the same minimal Pucci inequality on its interior. -/
theorem exists_smooth_pucci_min_subsolution (hn : 0 < n) (hl : 0 < l) (hlL : l ≤ L)
    (hu : ordinary_subsolution (pucci l L) (ball 0 1) u) (hε : 0 < ε) :
    ∃ w : Point n → ℝ, ContDiff ℝ ∞ w ∧
      ordinary_subsolution (pucci l L) (ball 0 (3/4)) w ∧
      ∀ x ∈ closedBall (0 : Point n) (3/4), |w x - u x| ≤ ε := by
  obtain ⟨w, hw, hs, he, _⟩ := exists_smooth_pucci_min_average hn hl hlL hu hε
  exact ⟨w, hw, hs, he⟩

end EndpointFN.Foundation

end
