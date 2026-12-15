/-
Copyright (c) 2026 PDEAtlas Team. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: PDEAtlas Team

Adapted for EndpointFN from the Gaussian contact barrier in
PDEAtlas revision 5300436219a68f880bcf0f57e45d7e4ad179e660,
MaximumPrinciple/RadialBarrier.lean and Harnack/Local/Barrier.lean.
Here the second Fréchet derivative is calculated in the coordinates of has_hessian.
The operator bound uses the difference of two positive semidefinite matrices.
-/
module

public import EndpointFN.Frozen.HasHessian
public import EndpointFN.Foundation.PucciDifference
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Ring

/-! # Centered Gaussian tests

The Hessian of a centered Gaussian is a positive multiple of a radial outer
product minus a scalar matrix. Only the traces of the two summands enter the
lower estimate for the minimal Pucci operator.
-/

@[expose] public section
noncomputable section

open Filter
open scoped RealInnerProductSpace ContDiff

namespace EndpointFN.Foundation

variable {n : ℕ} {l L : ℝ}

/-- The outer product of a real Euclidean vector with itself. -/
def radialMatrix {n : ℕ} (x : Point n) : Sym n :=
  ⟨Matrix.vecMulVec x.ofLp (star x.ofLp),
    (Matrix.posSemidef_vecMulVec_self_star x.ofLp).isHermitian.isSelfAdjoint⟩

theorem radialMatrix_posSemidef (x : Point n) : (radialMatrix x).val.PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star x.ofLp

theorem trace_radialMatrix (x : Point n) : (radialMatrix x).val.trace = ‖x‖ ^ 2 := by
  change (Matrix.vecMulVec x.ofLp (star x.ofLp)).trace = _
  rw [Matrix.trace_vecMulVec, ← EuclideanSpace.inner_eq_star_dotProduct, real_inner_self_eq_norm_sq]

theorem contDiff_gaussian_barrier (n : ℕ) (R t c : ℝ) :
    ContDiff ℝ ∞ (fun y : Point n =>
      c * (Real.exp (-t * ‖y‖ ^ 2) - Real.exp (-t * R ^ 2))) :=
  contDiff_const.mul ((contDiff_const.mul (contDiff_norm_sq ℝ)).exp.sub contDiff_const)

/-- Fréchet derivative of the Gaussian with its boundary value subtracted. -/
theorem hasFDerivAt_gaussian_barrier (R t c : ℝ) (x : Point n) :
    HasFDerivAt (fun y : Point n =>
      c * (Real.exp (-t * ‖y‖ ^ 2) - Real.exp (-t * R ^ 2)))
      ((-2 * c * t * Real.exp (-t * ‖x‖ ^ 2)) • innerSL ℝ x) x := by
  have hn := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have he := (hn.const_mul (-t)).exp
  refine ((he.sub_const (Real.exp (-t * R ^ 2))).const_mul c).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp only [smul_apply, smul_eq_mul, two_smul, add_apply]
  ring

/-- The exact symmetric Hessian in the prescribed orthonormal coordinates. -/
theorem has_hessian_gaussian_barrier (R t c : ℝ) (x : Point n) :
    has_hessian (fun y : Point n =>
      c * (Real.exp (-t * ‖y‖ ^ 2) - Real.exp (-t * R ^ 2))) x
      ((c * Real.exp (-t * ‖x‖ ^ 2)) •
        ((4 * t ^ 2) • radialMatrix x - (2 * t) • (1 : Sym n))) := by
  have hfd : fderiv ℝ (fun y : Point n =>
      c * (Real.exp (-t * ‖y‖ ^ 2) - Real.exp (-t * R ^ 2))) =
      fun y => (-2 * c * t * Real.exp (-t * ‖y‖ ^ 2)) • innerSL ℝ y :=
    funext fun y => (hasFDerivAt_gaussian_barrier R t c y).fderiv
  have hn := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hs := ((hn.const_mul (-t)).exp).const_mul (-2 * c * t)
  let I : Point n →L[ℝ] Point n →L[ℝ] ℝ := innerSL ℝ
  have hI (v z : Point n) : I v z = ⟪v, z⟫ := rfl
  have hd := hs.smul I.hasFDerivAt
  have hdv : HasFDerivAt (fun y => (-2 * c * t * Real.exp (-t * ‖y‖ ^ 2)) • innerSL ℝ y) _ x := hd
  refine ⟨Eventually.of_forall (fun y => (hasFDerivAt_gaussian_barrier R t c y).differentiableAt),
    ?_, fun i j => ?_⟩
  · rw [hfd]
    exact hd.differentiableAt
  rw [hfd, hdv.fderiv]
  change ((c * Real.exp (-t * ‖x‖ ^ 2)) •
    ((4 * t ^ 2) • Matrix.vecMulVec x.ofLp (star x.ofLp) -
      (2 * t) • (1 : Matrix (Fin n) (Fin n) ℝ))) i j = _
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.vecMulVec_apply,
    Matrix.one_apply, star_trivial, smul_apply, add_apply, smul_eq_mul, two_smul,
    ContinuousLinearMap.smulRight_apply, hI, innerSL_apply_apply, eq_comm,
    EuclideanSpace.inner_single_right, PiLp.single_apply, starRingEnd_apply, one_mul]
  ring

/-- Lower estimate for the minimal Pucci operator on the radial Hessian. -/
theorem pucci_min_gaussian_lower (hl : 0 < l) (hlL : l ≤ L)
    {t c : ℝ} (ht : 0 < t) (hc : 0 < c) (x : Point n) :
    c * Real.exp (-t * ‖x‖ ^ 2) * (2 * t) * (2 * t * l * ‖x‖ ^ 2 - L * n) ≤
      pucci l L ((c * Real.exp (-t * ‖x‖ ^ 2)) •
        ((4 * t ^ 2) • radialMatrix x - (2 * t) • (1 : Sym n))) := by
  have hP : ((4 * t ^ 2) • radialMatrix x).val.PosSemidef :=
    (radialMatrix_posSemidef x).smul (by positivity)
  have hQ : ((2 * t) • (1 : Sym n)).val.PosSemidef :=
    Matrix.PosSemidef.one.smul (by positivity)
  rw [pucci_smul _ _ _ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pucci_min_sub_lower hl hlL hP hQ)
    (by positivity))
  rw [selfAdjoint.val_smul, selfAdjoint.val_smul, Matrix.trace_smul, Matrix.trace_smul,
    trace_radialMatrix]
  change _ ≤ _ * (l * ((4 * t ^ 2) • ‖x‖ ^ 2) - L * ((2 * t) •
    (1 : Matrix (Fin n) (Fin n) ℝ).trace))
  rw [Matrix.trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul]
  exact le_of_eq (by ring)

end EndpointFN.Foundation

end
end
