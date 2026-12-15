module

public import EndpointFN.Frozen.Point
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Approximation in Lᵖ by normalized mollifiers

The argument averages translation errors with respect to the probability
measure of a normalized kernel. It applies to the actual representatives of
the Hessian entries, including when the exponent is one.
-/

public section

open MeasureTheory Filter Set ContinuousLinearMap
open scoped ENNReal Topology Convolution

namespace EndpointFN.Foundation

/-- Translations are strongly continuous in Lᵖ, expressed using function representatives. -/
theorem tendsto_eLpNorm_sub_translation_of_one_le {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] {p : ℝ} (hp : 1 ≤ p) {f : Point n → V}
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    Tendsto (fun z : Point n => eLpNorm (fun x => f (x - z) - f x)
      (ENNReal.ofReal p) volume) (𝓝 0) (𝓝 0) := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨hp1⟩
  let F : Lp V (ENNReal.ofReal p) (volume : Measure (Point n)) := hf.toLp f
  let T : Point n → C(Point n, Point n) := fun z =>
    ⟨fun x => x - z, continuous_id.sub continuous_const⟩
  have hT : Continuous T := ContinuousMap.continuous_of_continuous_uncurry T
    (continuous_snd.sub continuous_fst)
  have hpres : ∀ z : Point n, MeasurePreserving (T z) volume volume := by
    intro z
    change MeasurePreserving (fun x : Point n => x - z) volume volume
    simpa only [sub_eq_add_neg] using measurePreserving_add_right volume (-z)
  let τ : Point n → Lp V (ENNReal.ofReal p) (volume : Measure (Point n)) :=
    fun z => Lp.compMeasurePreserving (T z) (hpres z) F
  have hc : Continuous τ :=
    continuous_const.compMeasurePreservingLp hT hpres ENNReal.ofReal_ne_top
  have hmem : ∀ z : Point n, MemLp (fun x => f (x - z) - f x) (ENNReal.ofReal p) volume :=
    fun z => (hf.comp_measurePreserving (hpres z)).sub hf
  have hclass (z : Point n) :
      (hmem z).toLp (fun x => f (x - z) - f x) = τ z - F := by
    change ((hf.comp_measurePreserving (hpres z)).sub hf).toLp
      ((f ∘ T z) - f) = τ z - F
    rw [MemLp.toLp_sub (hf.comp_measurePreserving (hpres z)) hf,
      ← Lp.toLp_compMeasurePreserving hf (hpres z)]
  have hnorm (z : Point n) : eLpNorm (fun x => f (x - z) - f x) (ENNReal.ofReal p) volume =
      ‖τ z - F‖ₑ := by
    rw [← Lp.enorm_toLp (hmem z), hclass z]
  have hzero : τ 0 = F := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving F (hpres 0)] with x hx
    change τ 0 x = F (x - 0) at hx
    simpa only [sub_zero] using hx
  have hcsub : Continuous (fun z => τ z - F) := hc.sub continuous_const
  have hlim : Tendsto (fun z => ‖τ z - F‖ₑ) (𝓝 (0 : Point n)) (𝓝 0) := by
    simpa only [hzero, sub_self, enorm_zero] using
      (hcsub.enorm.tendsto (0 : Point n))
  exact hlim.congr' (Eventually.of_forall fun z => (hnorm z).symm)

private theorem integral_enorm_rpow_le {X V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {μ : Measure X} [IsProbabilityMeasure μ] {p : ℝ} (hp : 1 ≤ p)
    {v : X → V} (hv : AEStronglyMeasurable v μ) :
    ‖∫ x, v x ∂μ‖ₑ ^ p ≤ ∫⁻ x, ‖v x‖ₑ ^ p ∂μ := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hle : ‖∫ x, v x ∂μ‖ₑ ≤ eLpNorm v (ENNReal.ofReal p) μ :=
    (enorm_integral_le_lintegral_enorm v).trans
      (lintegral_enorm_le_eLpNorm_one.trans (eLpNorm_le_eLpNorm_of_exponent_le hp1))
  calc
    ‖∫ x, v x ∂μ‖ₑ ^ p ≤ (eLpNorm v (ENNReal.ofReal p) μ) ^ p :=
      ENNReal.rpow_le_rpow hle hp0.le
    _ = ∫⁻ x, ‖v x‖ₑ ^ p ∂μ := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ne_of_gt (ENNReal.ofReal_pos.mpr hp0))
        ENNReal.ofReal_ne_top hv, ENNReal.toReal_ofReal hp0.le]
      simpa only [one_div] using ENNReal.rpow_inv_rpow hp0.ne' _

private theorem integral_normed_density {n : ℕ} (φ : ContDiffBump (0 : Point n)) :
    ∫⁻ z, ENNReal.ofReal (φ.normed volume z) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal φ.integrable_normed
    (Eventually.of_forall φ.nonneg_normed), φ.integral_normed, ENNReal.ofReal_one]

private theorem normed_density_probability {n : ℕ} (φ : ContDiffBump (0 : Point n)) :
    IsProbabilityMeasure
      ((volume : Measure (Point n)).withDensity (fun z => ENNReal.ofReal (φ.normed volume z))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact integral_normed_density φ

private theorem eLpNorm_rpow_eq {X V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] {μ : Measure X} {p : ℝ} (hp : 0 < p)
    {v : X → V} (hv : AEStronglyMeasurable v μ) :
    (eLpNorm v (ENNReal.ofReal p) μ) ^ p = ∫⁻ x, ‖v x‖ₑ ^ p ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
    (ne_of_gt (ENNReal.ofReal_pos.mpr hp)) ENNReal.ofReal_ne_top hv,
    ENNReal.toReal_ofReal hp.le]
  simpa only [one_div] using ENNReal.rpow_inv_rpow hp.ne' _

/-- Bound the p-th power error by the weighted average of translation errors. -/
private theorem eLpNorm_normed_convolution_sub_rpow_le_of_one_le {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {p : ℝ} (hp : 1 ≤ p) {f : Point n → V}
    (hf : MemLp f (ENNReal.ofReal p) volume) (φ : ContDiffBump (0 : Point n)) :
    (eLpNorm (fun x => (∫ y, φ.normed volume (x - y) • f y) - f x)
      (ENNReal.ofReal p) volume) ^ p ≤
      ∫⁻ z, ENNReal.ofReal (φ.normed volume z) *
        (eLpNorm (fun x => f (x - z) - f x) (ENNReal.ofReal p) volume) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  let η : Point n → ℝ := φ.normed volume
  let ν : Measure (Point n) := volume.withDensity (fun z => ENNReal.ofReal (η z))
  let : IsProbabilityMeasure ν := normed_density_probability φ
  have hη : Measurable (fun z => ENNReal.ofReal (η z)) :=
    φ.continuous_normed.measurable.ennreal_ofReal
  have hηfin : ∀ᵐ z ∂volume, ENNReal.ofReal (η z) < ⊤ :=
    Eventually.of_forall fun z => ENNReal.ofReal_lt_top
  have hηreal (z : Point n) : (ENNReal.ofReal (η z)).toReal = η z :=
    ENNReal.toReal_ofReal (φ.nonneg_normed z)
  have hconv : ConvolutionExists η f (lsmul ℝ ℝ) volume :=
    φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
      φ.continuous_normed (hf.locallyIntegrable hp1)
  have hint (x : Point n) : Integrable (fun z => f (x - z)) ν := by
    apply (integrable_withDensity_iff_integrable_smul' hη hηfin).mpr
    simpa only [hηreal, lsmul_apply] using (hconv x).integrable
  have heq (x : Point n) :
      (∫ y, η (x - y) • f y) - f x = ∫ z, f (x - z) - f x ∂ν := by
    rw [integral_sub (hint x) (integrable_const (f x)), integral_const]
    simp only [probReal_univ, one_smul]
    rw [integral_withDensity_eq_integral_toReal_smul hη hηfin]
    simp only [hηreal]
    exact congrArg (fun v => v - f x) (convolution_lsmul_swap (f := η) (g := f) (x := x)).symm
  have herr : AEStronglyMeasurable
      (fun x => (∫ y, η (x - y) • f y) - f x) volume := by
    have hc : Continuous (η ⋆[lsmul ℝ ℝ, volume] f) :=
      φ.hasCompactSupport_normed.continuous_convolution_left (lsmul ℝ ℝ)
        φ.continuous_normed (hf.locallyIntegrable hp1)
    have ha := hc.aestronglyMeasurable.sub hf.aestronglyMeasurable
    change AEStronglyMeasurable (fun x => (η ⋆[lsmul ℝ ℝ, volume] f) x - f x) volume at ha
    simpa only [convolution_lsmul_swap] using ha
  have hjoint : AEStronglyMeasurable
      (fun w : Point n × Point n => f (w.1 - w.2) - f w.1) (volume.prod ν) :=
    (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_of_right_invariant volume ν)).sub
        hf.aestronglyMeasurable.comp_fst
  have hdiff (z : Point n) : AEStronglyMeasurable (fun x => f (x - z) - f x) volume := by
    have hpres : MeasurePreserving (fun x : Point n => x - z) volume volume := by
      simpa only [sub_eq_add_neg] using measurePreserving_add_right volume (-z)
    exact ((hf.comp_measurePreserving hpres).sub hf).aestronglyMeasurable
  calc
    (eLpNorm (fun x => (∫ y, η (x - y) • f y) - f x)
      (ENNReal.ofReal p) volume) ^ p
        = ∫⁻ x, ‖(∫ y, η (x - y) • f y) - f x‖ₑ ^ p := eLpNorm_rpow_eq hp0 herr
    _ ≤ ∫⁻ x, ∫⁻ z, ‖f (x - z) - f x‖ₑ ^ p ∂ν := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [heq x]
      exact integral_enorm_rpow_le hp
        ((hint x).sub (integrable_const (f x))).aestronglyMeasurable
    _ = ∫⁻ z, ∫⁻ x, ‖f (x - z) - f x‖ₑ ^ p ∂volume ∂ν :=
      lintegral_lintegral_swap (hjoint.enorm.pow_const p)
    _ = ∫⁻ z, ENNReal.ofReal (η z) *
        (∫⁻ x, ‖f (x - z) - f x‖ₑ ^ p) := by
      exact lintegral_withDensity_eq_lintegral_mul₀' hη.aemeasurable
        (hjoint.enorm.pow_const p).lintegral_prod_left'
    _ = ∫⁻ z, ENNReal.ofReal (η z) *
        (eLpNorm (fun x => f (x - z) - f x) (ENNReal.ofReal p) volume) ^ p := by
      apply lintegral_congr
      intro z
      rw [eLpNorm_rpow_eq hp0 (hdiff z)]

private theorem eLpNorm_normed_convolution_sub_le {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {p : ℝ} (hp : 1 ≤ p) {f : Point n → V}
    (hf : MemLp f (ENNReal.ofReal p) volume) (φ : ContDiffBump (0 : Point n))
    {ε : ℝ≥0∞} (hε : ∀ z ∈ Function.support (φ.normed volume),
      eLpNorm (fun x => f (x - z) - f x) (ENNReal.ofReal p) volume ≤ ε) :
    eLpNorm (fun x => (∫ y, φ.normed volume (x - y) • f y) - f x)
      (ENNReal.ofReal p) volume ≤ ε := by
  apply (ENNReal.rpow_le_rpow_iff (zero_lt_one.trans_le hp)).mp
  refine (eLpNorm_normed_convolution_sub_rpow_le_of_one_le hp hf φ).trans ?_
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal (φ.normed volume z) * ε ^ p := by
      apply lintegral_mono
      intro z
      by_cases hz : φ.normed volume z = 0
      · simp only [hz, ENNReal.ofReal_zero, zero_mul, le_refl]
      · exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow
          (hε z hz) (zero_le_one.trans hp))
    _ = ε ^ p := by
      rw [lintegral_mul_const _ φ.continuous_normed.measurable.ennreal_ofReal,
        integral_normed_density φ, one_mul]

/-- Every shrinking family of normalized smooth kernels approximates a global Lᵖ function. -/
theorem tendsto_eLpNorm_normed_convolution_sub_of_one_le {n : ℕ} {V ι : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {l : Filter ι} {φ : ι → ContDiffBump (0 : Point n)}
    (hφ : Tendsto (fun i => (φ i).rOut) l (𝓝 0))
    {p : ℝ} (hp : 1 ≤ p) {f : Point n → V}
    (hf : MemLp f (ENNReal.ofReal p) volume) :
    Tendsto (fun i => eLpNorm
      (fun x => (∫ y, (φ i).normed volume (x - y) • f y) - f x)
      (ENNReal.ofReal p) volume) l (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  have hsmall : ∀ᶠ z : Point n in 𝓝 0,
      eLpNorm (fun x => f (x - z) - f x) (ENNReal.ofReal p) volume ≤ ε :=
    ENNReal.tendsto_nhds_zero.mp (tendsto_eLpNorm_sub_translation_of_one_le hp hf) ε hε
  have hsupport := (ContDiffBump.tendsto_support_normed_smallSets
    (μ := (volume : Measure (Point n))) hφ).eventually hsmall.smallSets
  exact hsupport.mono fun i hi => eLpNorm_normed_convolution_sub_le hp hf (φ i) hi

end EndpointFN.Foundation

end
