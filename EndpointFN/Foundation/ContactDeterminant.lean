/-
Copyright (c) 2026 PDEAtlas Team. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: PDEAtlas Team

The eigenvalue product estimate adapts a trace bound derived from PDEAtlas revision
5300436219a68f880bcf0f57e45d7e4ad179e660. The proof here uses matrix eigenvalues
and obtains the trace bound directly from the ellipticity inequality of §2.
-/
module

public import EndpointFN.Foundation.SymmetricJet
public import EndpointFN.Foundation.Pucci

/-! # Determinant bound at a contact

The order of the quadratic forms makes B − A positive semidefinite. The lower
ellipticity inequality controls its trace. Taking an absolute value allows the
Jacobian to be written in the opposite order, A − B.
-/

public section

open scoped RealInnerProductSpace

namespace EndpointFN.Foundation

variable {n : ℕ} {A B : Point n →L[ℝ] Point n} {l L : ℝ} {F : Sym n → ℝ}

/-- The product of the nonnegative eigenvalues is at most the n-th power of their sum. -/
theorem abs_det_le_trace_pow_of_posSemidef {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) : |M.det| ≤ M.trace ^ n := by
  let e := hM.isHermitian.eigenvalues
  have he : ∀ i, 0 ≤ e i := hM.eigenvalues_nonneg
  have hd : M.det = ∏ i, e i := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hM.isHermitian.det_eq_prod_eigenvalues
  have ht : M.trace = ∑ i, e i := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hM.isHermitian.trace_eq_sum_eigenvalues
  rw [abs_of_nonneg hM.det_nonneg, hd, ht]
  calc
    ∏ i, e i ≤ ∏ _i : Fin n, ∑ j, e j := by
      exact Finset.prod_le_prod₀ (fun i _ => he i)
        (fun i hi => Finset.single_le_sum (fun j _ => he j) hi)
    _ = (∑ j, e j) ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Quadratic form ordering of the endomorphisms gives a positive semidefinite matrix. -/
theorem posSemidef_sub_matrixOfSymmetric
    (hA : ∀ v w, ⟪A v, w⟫ = ⟪A w, v⟫) (hB : ∀ v w, ⟪B v, w⟫ = ⟪B w, v⟫)
    (hle : ∀ v, ⟪A v, v⟫ ≤ ⟪B v, v⟫) :
    (matrixOfSymmetric B hB - matrixOfSymmetric A hA).val.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (matrixOfSymmetric B hB - matrixOfSymmetric A hA).property fun a => ?_
  let v : Point n := WithLp.toLp 2 a
  rw [star_trivial]
  change 0 ≤ v.ofLp ⬝ᵥ ((matrixOfSymmetric B hB).val - (matrixOfSymmetric A hA).val).mulVec v.ofLp
  rw [Matrix.sub_mulVec, dotProduct_sub, dotProduct_matrixOfSymmetric_mulVec hB,
    dotProduct_matrixOfSymmetric_mulVec hA]
  exact sub_nonneg.mpr (hle v)

/-- The determinant of the derivative in reverse order has the same absolute value. -/
theorem abs_det_sub_eq_abs_det_matrixOfSymmetric
    (hA : ∀ v w, ⟪A v, w⟫ = ⟪A w, v⟫) (hB : ∀ v w, ⟪B v, w⟫ = ⟪B w, v⟫) :
    |(A - B).det| = |(matrixOfSymmetric B hB - matrixOfSymmetric A hA).val.det| := by
  change |(A - B).det| = |((matrixOfSymmetric B hB).val - (matrixOfSymmetric A hA).val).det|
  rw [matrixOfSymmetric_eq_toMatrix, matrixOfSymmetric_eq_toMatrix,
    ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis,
    ContinuousLinearMap.toLinearMap_sub, map_sub, ← neg_sub, Matrix.det_neg, abs_mul, abs_pow,
    abs_neg, abs_one, one_pow, one_mul]

/-- A subsolution sign and a quadratic form comparison control the true Jacobian
by the positive part of the operator evaluated at the upper Hessian. -/
theorem abs_det_sub_le_of_elliptic (hF : elliptic l L F) (hl : 0 < l)
    (hA : ∀ v w, ⟪A v, w⟫ = ⟪A w, v⟫) (hB : ∀ v w, ⟪B v, w⟫ = ⟪B w, v⟫)
    (hle : ∀ v, ⟪A v, v⟫ ≤ ⟪B v, v⟫) (hFA : 0 ≤ F (matrixOfSymmetric A hA)) :
    |(A - B).det| ≤ (l⁻¹ * max (F (matrixOfSymmetric B hB)) 0) ^ n := by
  let X := matrixOfSymmetric A hA
  let Y := matrixOfSymmetric B hB
  have hp := posSemidef_sub_matrixOfSymmetric hA hB hle
  have h := (elliptic_add_bounds hF X hp).1
  change l * (Y - X).val.trace ≤ F (X + (Y - X)) - F X at h
  rw [add_sub_cancel] at h
  have ht : (Y - X).val.trace ≤ l⁻¹ * max (F Y) 0 :=
    (le_inv_mul_iff₀ hl).mpr (h.trans ((sub_le_self _ hFA).trans (le_max_left _ _)))
  rw [abs_det_sub_eq_abs_det_matrixOfSymmetric hA hB]
  exact (abs_det_le_trace_pow_of_posSemidef hp).trans (pow_le_pow_left₀ hp.trace_nonneg ht n)

end EndpointFN.Foundation

end
