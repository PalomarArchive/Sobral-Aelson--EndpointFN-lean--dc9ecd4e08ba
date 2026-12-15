module

public import EndpointFN.Foundation.WeightedRadial
public import EndpointFN.Foundation.PerronBasic
public import EndpointFN.Foundation.Pucci
import EndpointFN.Foundation.PucciMollification
import EndpointFN.Foundation.PucciTrace
import EndpointFN.Foundation.Hessian
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith

/-! # A weighted mean inequality for minimal Pucci subsolutions

Differentiate the weighted average along dilations. A bound on the compact
product justifies differentiation, following the compact-parameter argument
for differentiating an integral. The nonnegative first variation
gives the inequality for a smooth function. Uniform approximation removes the
smoothness assumption.
-/

public section

open MeasureTheory Metric Set Filter
open scoped ContDiff Topology

namespace EndpointFN.Foundation

variable {n : ℕ} {l L : ℝ} {u : Point n → ℝ}

private theorem smooth_radial_mean (hl : 0 < l) (hlL : l ≤ L)
    (hu : ContDiff ℝ ∞ u) (hs : ordinary_subsolution (pucci l L) (ball 0 (3/4)) u) :
    (∫ z in closedBall (0 : Point n) (1/2), radialWeight z) * u 0 ≤
      ∫ z in closedBall (0 : Point n) (1/2), radialWeight z * u z := by
  let K := closedBall (0 : Point n) (1/2)
  have hk : IsCompact K := isCompact_closedBall _ _
  let F := fun (t : ℝ) (z : Point n) => radialWeight z * u (t • z)
  let D := fun (t : ℝ) (z : Point n) => radialWeight z * fderiv ℝ u (t • z) z
  let A := fun t => ∫ z in K, F t z
  have hF (t) : Continuous (F t) :=
    continuous_radialWeight.mul (hu.continuous.comp (continuous_id.const_smul t))
  have hD : Continuous (fun p : ℝ × Point n => D p.1 p.2) :=
    (continuous_radialWeight.comp continuous_snd).mul
      (((hu.continuous_fderiv (by simp)).comp (continuous_fst.smul continuous_snd)).clm_apply
        continuous_snd)
  have hder (t : ℝ) : HasDerivAt A (∫ z in K, D t z) t := by
    obtain ⟨M, hM⟩ := ((isCompact_closedBall t 1).prod hk).exists_bound_of_continuousOn
      hD.continuousOn
    have hc : Continuous (D t) := continuous_radialWeight.mul
      (((hu.continuous_fderiv (by simp)).comp (continuous_id.const_smul t)).clm_apply
        continuous_id)
    have hB : IntegrableOn (fun _ : Point n => M) K := integrableOn_const hk.measure_lt_top.ne
    have hm : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) (volume.restrict K) :=
      Eventually.of_forall fun s => (hF s).aestronglyMeasurable
    have hb : ∀ᵐ z ∂volume.restrict K, ∀ s ∈ closedBall t 1, ‖D s z‖ ≤ M := by
      filter_upwards [ae_restrict_mem hk.measurableSet] with z hz s hs
      exact hM (s, z) ⟨hs, hz⟩
    have hd (z : Point n) (s : ℝ) : HasDerivAt (fun a => F a z) (D s z) s := by
      have hl : HasDerivAt (fun a : ℝ => a • z) z s := by
        simpa only [one_smul] using (hasDerivAt_id' s).smul_const z
      exact (((hu.differentiable (by simp) (s • z)).hasFDerivAt.comp_hasDerivAt s hl).const_mul (radialWeight z))
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
      (closedBall_mem_nhds t one_pos) hm ((hF t).continuousOn.integrableOn_compact hk)
      hc.aestronglyMeasurable hb hB (Eventually.of_forall fun z s _ => hd z s)).2
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope A (fun t => ∫ z in K, D t z)
    zero_lt_one (fun s _ => (hder s).continuousAt.continuousWithinAt) (fun s _ => hder s)
  have hpos : 0 ≤ ∫ z in K, D t z := by
    apply radial_variation_nonneg hu ht.1.le
    intro z hz
    have hx : t • z ∈ ball (0 : Point n) (3/4) := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg z) ht.2.le).trans_lt
        ((mem_closedBall_zero_iff.mp hz).trans_lt (by norm_num))
    have hu₂ : ContDiffAt ℝ 2 u (t • z) := (hu.of_le (by simp)).contDiffAt
    obtain ⟨H, hH⟩ := exists_has_hessian hu₂
    refine ⟨H, hH, trace_nonneg_of_pucci_min hl hlL (hs.2.2 _ hx u hu₂ H hH ?_)⟩
    rw [sub_self]
    exact Eventually.of_forall fun _ => le_rfl
  rw [he, sub_zero, div_one, sub_nonneg] at hpos
  simpa only [A, F, K, one_smul, zero_smul, integral_mul_const] using hpos

/-- Weighted submean inequality on the unit ball. -/
theorem pucci_min_radial_mean (hn : 0 < n) (hl : 0 < l) (hlL : l ≤ L)
    (hu : ordinary_subsolution (pucci l L) (ball 0 1) u) :
    (∫ z in closedBall (0 : Point n) (1/2), radialWeight z) * u 0 ≤
      ∫ z in closedBall (0 : Point n) (1/2), radialWeight z * u z := by
  let K := closedBall (0 : Point n) (1/2)
  let B := ∫ z in K, radialWeight z
  have hB : 0 ≤ B := integral_nonneg radialWeight_nonneg
  have hk : IsCompact K := isCompact_closedBall _ _
  have hi : IntegrableOn (fun z => radialWeight z * u z) K :=
    (continuous_radialWeight.continuousOn.mul
      (hu.2.1.mono (closedBall_subset_ball (by norm_num)))).integrableOn_compact hk
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨δ, hδ, hs⟩ := exists_pos_mul_lt hε (2 * B)
  obtain ⟨w, hw, hsub, happ⟩ := exists_smooth_pucci_min_subsolution hn hl hlL hu hδ
  have hh := smooth_radial_mean hl hlL hw hsub
  have hiw : IntegrableOn (fun z => radialWeight z * w z) K :=
    (continuous_radialWeight.mul hw.continuous).continuousOn.integrableOn_compact hk
  have hd : IntegrableOn (fun z => radialWeight z * δ) K :=
    (continuous_radialWeight.mul continuous_const).continuousOn.integrableOn_compact hk
  have hle : (∫ z in K, radialWeight z * w z) ≤
      (∫ z in K, radialWeight z * u z) + B * δ := by
    unfold B
    rw [← integral_mul_const, ← integral_add hi hd]
    apply setIntegral_mono_on hiw (hi.add hd) hk.measurableSet
    intro z hz
    have h := (abs_le.mp (happ z (closedBall_subset_closedBall (by norm_num) hz))).2
    rw [Pi.add_apply, ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [h]) (radialWeight_nonneg _)
  have h₀ := mul_le_mul_of_nonneg_left
    (abs_le.mp (happ 0 (mem_closedBall_self (by norm_num)))).1 hB
  unfold B K at hs h₀ hle
  linarith only [hs, h₀, hle, hh]

end EndpointFN.Foundation

end
