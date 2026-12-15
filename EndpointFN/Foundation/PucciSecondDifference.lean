module

public import EndpointFN.Foundation.PerronBasic
public import EndpointFN.Foundation.Pucci
import EndpointFN.Foundation.PucciMollification
import EndpointFN.Foundation.PucciTraceIntegral
import EndpointFN.Foundation.SecondDifferenceIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Interior L¹ estimate for the second difference of a Pucci supersolution

The negative function is a subsolution of the minimal operator. Smooth
approximants have integrable Hessian majorants uniformly in the smoothing
radius. Uniform convergence on the inner ball suffices to pass to the limit.
-/

public section

open MeasureTheory Metric Set Filter
open scoped ContDiff

namespace EndpointFN.Foundation

variable {n : ℕ} {l L M δ : ℝ} {u w : Point n → ℝ} {y : Point n}

private theorem second_difference_integral_approx (hw : Continuous w)
    (he : ∀ z ∈ closedBall (0 : Point n) (3/4), |w z - -u z| ≤ δ)
    (hy : ‖y‖ < 1/8) :
    (∫ z in ball (0 : Point n) (1/2), |u (z+y) + u (z-y) - 2*u z|) ≤
      (∫ z in ball (0 : Point n) (1/2), |w (z+y) + w (z-y) - 2*w z|) +
      volume.real (ball (0 : Point n) (1/2)) * (4*δ) := by
  let B := ball (0 : Point n) (1/2)
  let : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let f := fun z => |w (z+y) + w (z-y) - 2*w z|
  have hc : Continuous f := (((hw.comp (continuous_id.add continuous_const)).add
    (hw.comp (continuous_id.sub continuous_const))).sub (continuous_const.mul hw)).abs
  have hi : IntegrableOn f B :=
    (hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hj : Integrable (fun _ => 4*δ) (volume.restrict B) := integrable_const _
  have ha : Integrable (fun z => f z + 4*δ) (volume.restrict B) := hi.add hj
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) ha ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    have hzn : ‖z‖ < 1/2 := mem_ball_zero_iff.mp hz
    have hp := he (z+y) (mem_closedBall_zero_iff.mpr (by
      linarith only [hzn, hy, norm_add_le z y]))
    have hm := he (z-y) (mem_closedBall_zero_iff.mpr (by
      linarith only [hzn, hy, norm_sub_le z y]))
    have h₀ := he z (mem_closedBall_zero_iff.mpr (by linarith only [hzn]))
    let a := w (z+y) + w (z-y) - 2*w z
    have h₁ : a ≤ f z := le_abs_self _
    have h₂ : -a ≤ f z := neg_le_abs _
    unfold a at h₁ h₂
    rw [abs_le] at hm hp h₀ ⊢
    constructor <;> linarith only [h₁, h₂, hp.1, hp.2, hm.1, hm.2, h₀.1, h₀.2]
  · rw [integral_add hi hj, setIntegral_const, smul_eq_mul]

/-- A uniform estimate in every translation direction, including the zero vector.
Only the lower-contact inequality for the maximal Pucci operator is required. -/
theorem exists_pucci_second_diff_L1 (hn : 2 ≤ n) (hl : 0 < l) (hlL : l < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : Point n → ℝ) (M : ℝ), 0 ≤ M →
      ordinary_subsolution (pucci l L) (ball 0 1) (-h) →
      (∀ x ∈ ball (0 : Point n) 1, |h x| ≤ M) →
      ∀ y : Point n, ‖y‖ < 1/8 →
        (∫ z in ball (0 : Point n) (1/2), |h (z+y) + h (z-y) - 2*h z|) ≤ C * ‖y‖ ^ 2 * M := by
  obtain ⟨C, hC, hmass⟩ := exists_pucci_hessian_majorant n hl hlL
  refine ⟨2*C, by positivity, ?_⟩
  intro h M hM hsub hb y hy
  apply le_of_forall_pos_le_add
  intro ε hε
  let V := volume.real (ball (0 : Point n) (1/2))
  obtain ⟨δ, hδ, hsmall⟩ := exists_pos_mul_lt hε (2*C * ‖y‖ ^ 2 + 4*V)
  obtain ⟨w, hw, hs, he⟩ :=
    exists_smooth_pucci_min_subsolution (by omega) hl hlL.le hsub hδ
  have hwM (z) (hz : z ∈ closedBall (0 : Point n) (3/4)) : |w z| ≤ M + δ := by
    have h₁ := abs_le.mp (he z hz)
    have h₂ := abs_le.mp (hb z (closedBall_subset_ball (by norm_num) hz))
    simp only [Pi.neg_apply] at h₁
    exact abs_le.mpr (by constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2])
  obtain ⟨T, hc, hi, hpos, hbound, hd⟩ := hmass w hw hs (M+δ) (add_nonneg hM hδ.le) hwM
  have ht := (integral_second_difference_of_majorant hw hc hi hpos hd hy).trans
    (mul_le_mul_of_nonneg_left hbound (by positivity))
  apply le_trans (second_difference_integral_approx hw.continuous he hy)
  unfold V at hsmall
  linarith only [ht, hsmall]

end EndpointFN.Foundation

end
