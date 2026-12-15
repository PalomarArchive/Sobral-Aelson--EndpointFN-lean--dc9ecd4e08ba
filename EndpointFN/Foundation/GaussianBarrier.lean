/-
Copyright (c) 2026 PDEAtlas Team. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: PDEAtlas Team

Adapted for EndpointFN from the Gaussian contact barrier in
PDEAtlas revision 5300436219a68f880bcf0f57e45d7e4ad179e660,
MaximumPrinciple/RadialBarrier.lean and Harnack/Local/Barrier.lean.
The constants here bound the negative part of the minimal Pucci operator
and make the sign strictly positive outside the smaller open ball.
-/
module

public import EndpointFN.Foundation.GaussianHessian
import EndpointFN.Foundation.Hessian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A smooth Gaussian barrier for contact localization

A centered Gaussian minus its value on the sphere is rescaled to be at least
two on the inner half ball. The decay parameter is chosen so that the radial
part of the Hessian dominates the negative scalar part at distance at least ρ.
-/

public section

open Set Metric
open scoped ContDiff

namespace EndpointFN.Foundation

/-- The function, its continuous classical Hessian, and both bounds are chosen
before the subsolution. The bound on the negative part holds on the entire space. -/
theorem exists_gaussian_barrier (n : ℕ) {l L R ρ : ℝ}
    (hl : 0 < l) (hlL : l ≤ L) (hR : 0 < R) (hρ : 0 < ρ) :
    ∃ (φ : Point n → ℝ) (H : Point n → Sym n) (M C : ℝ),
      ContDiff ℝ ∞ φ ∧ Continuous H ∧ (∀ x, has_hessian φ x (H x)) ∧
      0 < M ∧ 0 < C ∧ (∀ x, φ x ≤ M) ∧
      (∀ x ∈ closedBall (0 : Point n) (R / 2), 2 ≤ φ x) ∧
      (∀ x ∈ sphere (0 : Point n) R, φ x = 0) ∧
      (∀ x, ρ ≤ ‖x‖ → 0 < pucci l L (H x)) ∧
      ∀ x, max (-pucci l L (H x)) 0 ≤ C := by
  have hL := hl.trans_le hlL
  let t := (L * n + 1) / (2 * l * ρ ^ 2)
  have ht : 0 < t := by unfold t; positivity
  have hsteep : 2 * t * l * ρ ^ 2 = L * n + 1 := by
    calc
      _ = t * (2 * l * ρ ^ 2) := by ring
      _ = _ := div_mul_cancel₀ _ (by positivity)
  let d := Real.exp (-t * (R / 2) ^ 2) - Real.exp (-t * R ^ 2)
  have hd : 0 < d := by
    apply sub_pos.mpr
    apply Real.exp_lt_exp.mpr
    exact mul_lt_mul_of_neg_left (by nlinarith only [sq_pos_of_pos hR]) (neg_neg_of_pos ht)
  let M := 2 / d
  have hM : 0 < M := div_pos (by norm_num) hd
  let φ := fun x : Point n => M * (Real.exp (-t * ‖x‖ ^ 2) - Real.exp (-t * R ^ 2))
  let H := fun x : Point n => (M * Real.exp (-t * ‖x‖ ^ 2)) •
    ((4 * t ^ 2) • radialMatrix x - (2 * t) • (1 : Sym n))
  have hφ : ContDiff ℝ ∞ φ := contDiff_gaussian_barrier n R t M
  have hH : ∀ x, has_hessian φ x (H x) := has_hessian_gaussian_barrier R t M
  have hcH : Continuous H := by
    have h₂ : ContDiff ℝ 2 φ := hφ.of_le (by simp)
    exact continuousOn_univ.mp (continuousOn_of_has_hessian isOpen_univ h₂.contDiffOn
      (fun x _ => hH x))
  let C := M * (2 * t) * (L * n + 1)
  have hC : 0 < C := by unfold C; positivity
  have hexp (x : Point n) : Real.exp (-t * ‖x‖ ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (sq_nonneg _))
  have hbound (x : Point n) :
      M * Real.exp (-t * ‖x‖ ^ 2) * (2 * t) * (2 * t * l * ‖x‖ ^ 2 - L * n) ≤ pucci l L (H x) :=
    pucci_min_gaussian_lower hl hlL ht hM x
  refine ⟨φ, H, M, C, hφ, hcH, hH, hM, hC, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact (mul_le_mul_of_nonneg_left
      ((sub_le_self _ (Real.exp_pos _).le).trans (hexp x)) hM.le).trans_eq (mul_one _)
  · intro x hx
    have hxR : ‖x‖ ≤ R / 2 := by simpa only [mem_closedBall, dist_zero_right] using hx
    have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ R / 2)).mpr hxR
    have he : Real.exp (-t * (R / 2) ^ 2) ≤ Real.exp (-t * ‖x‖ ^ 2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hsq (neg_nonpos.mpr ht.le))
    have hMd : M * d = 2 := div_mul_cancel₀ _ hd.ne'
    exact hMd.symm.le.trans (mul_le_mul_of_nonneg_left
      (sub_le_sub he (le_refl (Real.exp (-t * R ^ 2)))) hM.le)
  · intro x hx
    have he : ‖x‖ = R := by simpa only [mem_sphere, dist_zero_right] using hx
    simp only [φ, he, sub_self, mul_zero]
  · intro x hx
    have hsq := (sq_le_sq₀ hρ.le (norm_nonneg _)).mpr hx
    have hbig := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2 * t * l by positivity)
    have hp : 0 < 2 * t * l * ‖x‖ ^ 2 - L * n := by linarith only [hbig, hsteep]
    exact lt_of_lt_of_le (mul_pos (by positivity) hp) (hbound x)
  · intro x
    refine max_le ?_ hC.le
    calc
      _ ≤ -(M * Real.exp (-t * ‖x‖ ^ 2) * (2 * t) * (2 * t * l * ‖x‖ ^ 2 - L * n)) :=
        neg_le_neg (hbound x)
      _ = M * Real.exp (-t * ‖x‖ ^ 2) * (2 * t) * (L * n - 2 * t * l * ‖x‖ ^ 2) := by
        rw [← mul_neg, neg_sub]
      _ ≤ M * Real.exp (-t * ‖x‖ ^ 2) * (2 * t) * (L * n + 1) :=
        mul_le_mul_of_nonneg_left ((sub_le_self _ (by positivity)).trans
          (le_add_of_nonneg_right zero_le_one)) (by positivity)
      _ ≤ C := by
        have hMe := (mul_le_mul_of_nonneg_left (hexp x) hM.le).trans_eq (mul_one M)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMe (by positivity))
          (by positivity)

end EndpointFN.Foundation

end
