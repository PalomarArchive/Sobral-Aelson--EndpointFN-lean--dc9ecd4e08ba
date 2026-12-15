module

public import EndpointFN.Frozen.Point
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith

/-! # A directional mean estimate across the origin

For degree one and real homogeneity the restriction to any line through zero
is linear, even when differentiability at zero fails. Other segments use
the ordinary mean value theorem.
-/

public section
open Set Metric EndpointFN
namespace EndpointFN.Cartan

variable {n : ℕ} {x y : Point n}

/-- The derivative of a homogeneous function on the punctured space. -/
theorem deriv_under_scaling {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point n → E} {t c : ℝ} (ht : 0 < t)
    (hd : DifferentiableAt ℝ f x) (hs : ∀ z, f (t • z) = c • f z) :
    fderiv ℝ f (t • x) = (c/t) • fderiv ℝ f x := by
  have he : (fun z => f (t • z)) = (fun z => c • f z) := funext hs
  have h := congrArg (fun g => fderiv ℝ g x) he
  rw [fderiv_comp_smul, fderiv_fun_const_smul hd] at h
  rw [div_eq_inv_mul, ← smul_smul, ← h, inv_smul_smul₀ ht.ne']

theorem directional_mean {f : Point n → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hf : ∀ z ≠ 0, DifferentiableAt ℝ f z)
    (hs : ∀ (t : ℝ) z, f (t • z) = t * f z)
    (hb : ∀ z, ‖z‖ = 1 → fderiv ℝ f z (x - y) ≤ D) :
    f x - f y ≤ D := by
  by_cases h : x = y
  · simpa only [h, sub_self] using hD
  let w := x - y
  have hw : w ≠ 0 := sub_ne_zero.mpr h
  have hd (z : Point n) (hz : z ≠ 0) : fderiv ℝ f z w ≤ D := by
    have ht := inv_pos.mpr (norm_pos_iff.mpr hz)
    have hc := deriv_under_scaling ht (hf z hz) (c := ‖z‖⁻¹) (hs _)
    rw [div_self ht.ne', one_smul] at hc
    rw [← hc]
    apply hb
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  let l := fun t : ℝ => y + t • w
  by_cases hzero : ∃ t : ℝ, l t = 0
  · obtain ⟨t,ht⟩ := hzero
    have hy : y = (-t) • w := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left ht
    have hx : x = (1-t) • w := by
      rw [sub_smul,one_smul,sub_eq_add_neg,← neg_smul,← hy]
      exact (sub_add_cancel x y).symm
    have hw' : HasDerivAt (fun s : ℝ => s • w) w 1 := by
      simpa only [one_smul] using (hasDerivAt_id' (1 : ℝ)).smul_const w
    have hw₂ : DifferentiableAt ℝ f ((1 : ℝ) • w) := by rw [one_smul]; exact hf w hw
    have hh := hw₂.hasFDerivAt.comp_hasDerivAt 1 hw'
    have he : f ∘ (fun s : ℝ => s • w) = (fun s : ℝ => s * f w) := funext fun s => hs s w
    rw [he,one_smul] at hh
    have hw₁ := hh.unique ((hasDerivAt_id' (1 : ℝ)).mul_const (f w))
    rw [one_mul] at hw₁
    have hfw : f w ≤ D := hw₁ ▸ hd w hw
    rw [hx,hy,hs,hs]
    linarith only [hfw]
  have ht (s : ℝ) : HasDerivAt (f ∘ l) (fderiv ℝ f (l s) w) s := by
    apply (hf _ (fun h => hzero ⟨s,h⟩)).hasFDerivAt.comp_hasDerivAt
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const w).const_add y
  obtain ⟨c,_,hc⟩ := exists_deriv_eq_slope (f ∘ l) zero_lt_one
    (fun _ _ => (ht _).continuousAt.continuousWithinAt)
    (fun _ _ => (ht _).differentiableAt.differentiableWithinAt)
  have h1 : l 1 = x := by simp [l,w]
  have h0 : l 0 = y := by simp [l]
  rw [(ht _).deriv,Function.comp_apply,Function.comp_apply,h1,h0, sub_zero,div_one] at hc
  exact hc ▸ hd (l c) (fun h => hzero ⟨c,h⟩)

end EndpointFN.Cartan
end
