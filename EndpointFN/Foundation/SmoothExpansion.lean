/-
Copyright (c) 2026 PDEAtlas Team. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: PDEAtlas Team

EndpointFN adapts the inverse Riesz calculation for the Euclidean Hessian from
PDEAtlas revision 5300436219a68f880bcf0f57e45d7e4ad179e660.
-/
module

public import EndpointFN.Foundation.SymmetricJet
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Euclidean second-order expansions and uniform support

The gradient identities use the inverse Riesz map. The Taylor remainder follows from the mean value
inequality after removing the entire quadratic polynomial.
-/

public section

open Set Filter Metric
open scoped Topology RealInnerProductSpace Asymptotics

namespace EndpointFN.Foundation

variable {n : ℕ} {w : Point n → ℝ} {x : Point n} {H : Sym n}

theorem contDiff_gradient_two (hw : ContDiff ℝ 2 w) :
    ContDiff ℝ 1 (gradient w) := by
  let R := (InnerProductSpace.toDual ℝ (Point n)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact R.contDiff.comp (hw.fderiv_right (by norm_num))

theorem snd_fderiv_gradient (hw : ContDiff ℝ 2 w) (x : Point n) :
    fderiv ℝ (fderiv ℝ w) x = (innerSL ℝ).comp (fderiv ℝ (gradient w) x) := by
  let R := (InnerProductSpace.toDual ℝ (Point n)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hd := (hw.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  have h : HasFDerivAt (gradient w) (R.comp (fderiv ℝ (fderiv ℝ w) x)) x :=
    R.hasFDerivAt.comp x hd.hasFDerivAt
  rw [h.fderiv]
  ext v z
  exact InnerProductSpace.toDual_symm_apply.symm

theorem smooth_gradient_symm (hw : ContDiff ℝ 2 w) (x v z : Point n) :
    ⟪fderiv ℝ (gradient w) x v, z⟫ = ⟪fderiv ℝ (gradient w) x z, v⟫ := by
  have h := (hw.contDiffAt (x := x)).isSymmSndFDerivAt (by norm_num)
  have hs := h.eq v z
  rw [snd_fderiv_gradient hw x] at hs
  exact hs

theorem smooth_matrix_eq (hw : ContDiff ℝ 2 w) (hH : has_hessian w x H) :
    matrixOfSymmetric (fderiv ℝ (gradient w) x) (smooth_gradient_symm hw x) = H := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  rw [hH.2.2, snd_fderiv_gradient hw]
  rfl

theorem smooth_peano (hw : ContDiff ℝ 2 w) (x : Point n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, |w y - w x - ⟪gradient w x, y-x⟫ -
      (1/2 : ℝ) * ⟪fderiv ℝ (gradient w) x (y-x), y-x⟫| ≤ ε * ‖y-x‖^2 := by
  let A := fderiv ℝ (gradient w) x
  let T := fun y => w x + ⟪gradient w x, y - x⟫ + (1/2 : ℝ) * ⟪A (y - x), y - x⟫
  have hd (z : Point n) := symmetric_quadratic_derivatives
    (smooth_gradient_symm hw x) (w x) (gradient w x) x z
  have h1 : fderiv ℝ w x = fderiv ℝ T x := by
    have hg : fderiv ℝ w x = innerSL ℝ (gradient w x) :=
      ((hw.differentiable (by norm_num) x).hasGradientAt.hasFDerivAt.fderiv)
    unfold T A
    rw [hg, (hd x).1.fderiv, sub_self, map_zero, add_zero]
  let D := fderiv ℝ w - fderiv ℝ T
  have he : D x = 0 := sub_eq_zero.mpr h1
  have h2 : HasFDerivAt D (0 : Point n →L[ℝ] Point n →L[ℝ] ℝ) x := by
    have hh := ((hw.fderiv_right (m := 1) (by norm_num)).differentiable
      (by norm_num) x).hasFDerivAt
    rw [snd_fderiv_gradient hw] at hh
    simpa only [sub_self] using hh.sub (hd x).2
  have ho : D =o[𝓝[univ] x] (fun y => ‖y-x‖ ^ 1) := by
    rw [nhdsWithin_univ, Asymptotics.isLittleO_iff]
    intro c hc
    have h := Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp h2) hc
    simpa only [he, sub_zero, zero_apply, pow_one, norm_norm] using h
  have ht := convex_univ.isLittleO_pow_succ (f := w - T) (mem_univ x)
    (fun y _ => ((hw.differentiable (by norm_num) y).hasFDerivAt.sub
      (show DifferentiableAt ℝ T y from (hd y).1.differentiableAt).hasFDerivAt).hasFDerivWithinAt) ho
  rw [nhdsWithin_univ] at ht
  filter_upwards [Asymptotics.isLittleO_iff.mp ht hε] with y hy
  have hTx : T x = w x := by simp [T]
  have hTy : (w - T) y - (w - T) x = w y - w x - ⟪gradient w x, y-x⟫ -
      1/2 * ⟪A (y-x), y-x⟫ := by
    rw [Pi.sub_apply, Pi.sub_apply, hTx]
    dsimp only [T]
    ring
  rw [hTy, Real.norm_eq_abs, norm_pow, norm_norm] at hy
  exact hy

/-- Uniform one-sided Taylor bound on a compact convex set. -/
theorem smooth_upper_support (hw : ContDiff ℝ 2 w)
    {K : Set (Point n)} (hc : IsCompact K) (hk : Convex ℝ K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ∀ y ∈ K,
      w y ≤ w x + ⟪gradient w x, y-x⟫ + M * ‖y-x‖^2 := by
  have hd := hw.fderiv_right (m := 1) (by norm_num)
  obtain ⟨M, hM, hb⟩ := (hc.image (hd.continuous_fderiv one_ne_zero)).isBounded.exists_pos_norm_le
  refine ⟨M, hM.le, ?_⟩
  intro x hx y hy
  have h := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le'
    (φ := fderiv ℝ w x) (C := M * ‖y-x‖) (fun z _ => hw.differentiable (by norm_num) z)
    (fun z hz => (hk.norm_image_sub_le_of_norm_fderiv_le
      (fun u _ => hd.differentiable (by norm_num) u)
      (fun u hu => hb _ (mem_image_of_mem _ hu)) hx (hk.segment_subset hx hy hz)).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) hM.le))
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  have hg : fderiv ℝ w x = innerSL ℝ (gradient w x) :=
    (hw.differentiable (by norm_num) x).hasGradientAt.hasFDerivAt.fderiv
  rw [Real.norm_eq_abs, hg, mul_assoc, ← sq] at h
  change |w y - w x - ⟪gradient w x, y-x⟫| ≤ _ at h
  linarith only [(abs_le.mp h).2]

end EndpointFN.Foundation
end
