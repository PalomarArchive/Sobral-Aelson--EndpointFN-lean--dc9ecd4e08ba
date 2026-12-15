module

public import EndpointFN.Foundation.PucciMollification
import EndpointFN.Foundation.PucciTrace
import EndpointFN.Foundation.RhsComparison
import EndpointFN.Foundation.ClassicalContact
import EndpointFN.Foundation.PerronTranslation
import EndpointFN.Foundation.Hessian
import EndpointFN.Foundation.Quadratic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two-sided second differences of semiconcave minimal Pucci subsolutions

A centered second difference of a smooth function has twice the Hessian
at the origin. The upper bound on that difference therefore bounds the
trace from above. The strict Pucci cone then bounds both signs of every
directional second derivative.
-/

public section

open Metric MeasureTheory Set Filter
open scoped ContDiff Topology

namespace EndpointFN.Foundation

variable {n : ℕ} {l L K : ℝ} {u w : Point n → ℝ} {x y : Point n}

/-- Semiconcavity near one point controls the trace of a classical Hessian there. -/
theorem trace_le_of_second_difference {H : Sym n} (hH : has_hessian w x H)
    (hd : ∀ᶠ v in 𝓝 (0 : Point n), w (x+v) + w (x-v) - 2*w x ≤ K * ‖v‖ ^ 2) :
    H.val.trace ≤ n * K := by
  have hp : has_hessian (fun v => w (x+v)) 0 H := by
    simpa only [neg_add_cancel, sub_neg_eq_add, add_comm x] using has_hessian_translate hH (-x)
  have hm : has_hessian (fun v => w (x-v)) 0 H := by
    have he := has_hessian_comp_smul (v := fun v => w (x+v)) (x := 0) (-1)
      (show has_hessian _ ((-1 : ℝ) • (0 : Point n)) H by rwa [smul_zero])
    simpa only [neg_one_smul, neg_sq, one_pow, one_smul, sub_eq_add_neg] using he
  have htest := has_hessian_sub (has_hessian_quadratic K (0 : Point n)) (has_hessian_add hp hm)
  have hmin : IsLocalMin ((fun v => K * ‖v‖ ^ 2) -
      ((fun v => w (x+v)) + fun v => w (x-v))) 0 := by
    filter_upwards [hd] with v hv
    change K * ‖(0 : Point n)‖ ^ 2 - (w (x+0) + w (x-0)) ≤
      K * ‖v‖ ^ 2 - (w (x+v) + w (x-v))
    rw [norm_zero, add_zero, sub_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    linarith only [hv]
  have htr := (posSemidef_of_isLocalMin htest hmin).trace_nonneg
  change 0 ≤ ((2*K) • (1 : Matrix (Fin n) (Fin n) ℝ) - (H.val + H.val)).trace at htr
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
    Matrix.trace_add] at htr
  linarith only [htr]

private theorem segment_remainder_le (hw : ContDiff ℝ ∞ w)
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, |fderiv ℝ (fderiv ℝ w) (t • y) y y| ≤ K) :
    |w y - w 0 - fderiv ℝ w 0 y| ≤ K := by
  let z := fun t : ℝ => t • y
  let p := fun t => fderiv ℝ w (z t) y
  let q := fun t => fderiv ℝ (fderiv ℝ w) (z t) y y
  let f := fun t => w (z t) + (1-t) * p t
  have hD : ContDiff ℝ ∞ (fderiv ℝ w) := hw.fderiv_right (by simp)
  have hder (t : ℝ) : HasDerivAt f ((1-t) * q t) t := by
    have hzt : HasDerivAt z y t := by simpa only [one_smul] using (hasDerivAt_id' t).smul_const y
    have h₁ : HasDerivAt (fun s => w (z s)) (p t) t :=
      (hw.differentiable (by simp) (z t)).hasFDerivAt.comp_hasDerivAt t hzt
    have h₂ : HasDerivAt p (q t) t := by
      have h := ((hD.differentiable (by simp) (z t)).hasFDerivAt.comp_hasDerivAt t hzt).clm_apply
        (hasDerivAt_const t y)
      rw [map_zero, add_zero] at h
      exact h
    have h₃ := h₁.add (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).mul h₂)
    rw [zero_sub, neg_one_mul, add_neg_cancel_left] at h₃
    exact h₃
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f (fun t => (1-t) * q t) zero_lt_one
    (fun s _ => (hder s).continuousAt.continuousWithinAt) (fun s _ => hder s)
  simp only [f, z, p, one_smul, zero_smul, sub_self, sub_zero, zero_mul, one_mul, add_zero,
    div_one] at he
  rw [sub_sub, ← he, abs_mul, abs_of_pos (sub_pos.mpr ht.2)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ ht.1.le)).trans (hd _ ht)

/-- A probability average of a function with an upper second-difference bound
retains that bound throughout a smaller ball. -/
private theorem averaging_second_difference (μ : Measure (Point n)) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ z ∂μ, ‖z‖ < 1/8)
    (he : ∀ x ∈ closedBall (0 : Point n) (3/4), Integrable (fun z => u (x-z)) μ ∧
      w x = ∫ z, u (x-z) ∂μ)
    (hu : ∀ x ∈ ball (0 : Point n) (1/4), ∀ v : Point n, ‖v‖ < 1/16 →
      u (x+v) + u (x-v) - 2*u x ≤ K * ‖v‖ ^ 2)
    (hx : x ∈ ball (0 : Point n) (1/8)) :
    ∀ᶠ v in 𝓝 (0 : Point n), w (x+v) + w (x-v) - 2*w x ≤ K * ‖v‖ ^ 2 := by
  filter_upwards [ball_mem_nhds (0 : Point n) (by norm_num : (0 : ℝ) < 1/16)] with v hv
  have hxn := mem_ball_zero_iff.mp hx
  have hvn := mem_ball_zero_iff.mp hv
  obtain ⟨ip, hp⟩ := he (x+v) (mem_closedBall_zero_iff.mpr (by
    linarith only [hxn, hvn, norm_add_le x v]))
  obtain ⟨im, hm⟩ := he (x-v) (mem_closedBall_zero_iff.mpr (by
    linarith only [hxn, hvn, norm_sub_le x v]))
  obtain ⟨i₀, h₀⟩ := he x (mem_closedBall_zero_iff.mpr (by linarith only [hxn]))
  have ipm : Integrable (fun z => u (x+v-z) + u (x-v-z)) μ := ip.add im
  rw [hp, hm, h₀, ← integral_add ip im, ← integral_const_mul, ← integral_sub ipm (i₀.const_mul 2)]
  have ha : Integrable (fun z => u (x+v-z) + u (x-v-z) - 2*u (x-z)) μ := (ip.add im).sub (i₀.const_mul 2)
  refine (integral_mono_ae ha (integrable_const (K * ‖v‖ ^ 2)) ?_).trans_eq ?_
  · filter_upwards [hμ] with z hz
    have hnear : x-z ∈ ball (0 : Point n) (1/4) :=
      mem_ball_zero_iff.mpr (by linarith only [norm_sub_le x z, hz, hxn])
    simpa only [show x-z+v = x+v-z by abel, show x-z-v = x-v-z by abel] using hu _ hnear _ hvn
  · simp only [integral_const, probReal_univ, one_smul]

private theorem smooth_second_difference_of_trace (hl : 0 < l) (hlL : l < L)
    (hw : ContDiff ℝ ∞ w) (hs : ordinary_subsolution (pucci l L) (ball 0 (3/4)) w)
    (ht : ∀ x ∈ ball (0 : Point n) (1/8),
      ∀ᶠ v in 𝓝 (0 : Point n), w (x+v) + w (x-v) - 2*w x ≤ K * ‖v‖ ^ 2)
    (hy : ‖y‖ < 1/8) :
    |w y + w (-y) - 2*w 0| ≤ 2 * (‖y‖ ^ 2 * (((L+l)/(L-l)) * (n*K))) := by
  have hk := (div_pos (add_pos (hl.trans hlL) hl) (sub_pos.mpr hlL)).le
  have hstep (v : Point n) (hv : ‖v‖ < 1/8) :
      |w v - w 0 - fderiv ℝ w 0 v| ≤ ‖v‖ ^ 2 * (((L+l)/(L-l)) * (n*K)) := by
    apply segment_remainder_le hw
    intro t htv
    have hx : t • v ∈ ball (0 : Point n) (1/8) := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos htv.1]
      exact (mul_le_of_le_one_left (norm_nonneg v) htv.2.le).trans_lt hv
    have hc : ContDiffAt ℝ 2 w (t • v) := (hw.of_le (by simp)).contDiffAt
    obtain ⟨H, hH⟩ := exists_has_hessian hc
    have hp : 0 ≤ pucci l L H := by
      apply hs.2.2 _ (ball_subset_ball (by norm_num) hx) w hc H hH
      rw [sub_self]
      exact Eventually.of_forall fun _ => le_rfl
    exact (abs_snd_fderiv_le_trace hlL hH hp v).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (trace_le_of_second_difference hH (ht _ hx)) hk) (sq_nonneg _))
  have h₁ := hstep y hy
  have h₂ := hstep (-y) (by rwa [norm_neg])
  rw [norm_neg] at h₂
  have he : w y + w (-y) - 2*w 0 =
      (w y - w 0 - fderiv ℝ w 0 y) + (w (-y) - w 0 - fderiv ℝ w 0 (-y)) := by
    rw [map_neg]
    ring
  rw [he, two_mul]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

/-- Semiconcavity on the inner quarter ball gives a two-sided estimate at the
origin. The uniform error of the smooth average tends to zero at all three points. -/
theorem second_difference_of_semiconcave_min_subsolution (hn : 0 < n)
    (hl : 0 < l) (hlL : l < L) (hs : ordinary_subsolution (pucci l L) (ball 0 1) u)
    (hu : ∀ x ∈ ball (0 : Point n) (1/4), ∀ v : Point n, ‖v‖ < 1/16 →
      u (x+v) + u (x-v) - 2*u x ≤ K * ‖v‖ ^ 2)
    (hy : ‖y‖ < 1/8) :
    |u y + u (-y) - 2*u 0| ≤ 2 * (‖y‖ ^ 2 * (((L+l)/(L-l)) * (n*K))) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨w, hw, hsub, he, μ, hprob, hμ, hint⟩ :=
    exists_smooth_pucci_min_average hn hl hlL.le hs (show 0 < ε / 4 by positivity)
  have h := smooth_second_difference_of_trace hl hlL hw hsub
    (fun _ hx => averaging_second_difference μ hμ hint hu hx) hy
  have h₀ := he 0 (mem_closedBall_self (by norm_num))
  have h₁ := he y (mem_closedBall_zero_iff.mpr (by linarith only [hy]))
  have h₂ := he (-y) (mem_closedBall_zero_iff.mpr (by rw [norm_neg]; linarith only [hy]))
  rw [abs_le] at h h₀ h₁ h₂ ⊢
  constructor <;> linarith only [h.1, h.2, h₀.1, h₀.2, h₁.1, h₁.2, h₂.1, h₂.2]

end EndpointFN.Foundation

end
