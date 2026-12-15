module

public import EndpointFN.Foundation.Pucci
public import Mathlib.Analysis.Matrix.Normed

/-!
# Uniform Lipschitz bound for elliptic operators

The matrix norm throughout this file is the Frobenius norm. The constant in the bound
depends only on the dimension and the upper ellipticity coefficient.
-/

public section

namespace EndpointFN.Foundation

open scoped Matrix.Norms.Frobenius

variable {n : ℕ} {l L : ℝ} {G : Sym n → ℝ}

/-- A unit eigenvector, written as a single column, bounds the eigenvalue by the Frobenius norm. -/
theorem abs_eigenvalue_le_frobenius (X : Sym n) (i : Fin n) :
    |(show X.val.IsHermitian from X.property).eigenvalues i| ≤ ‖X.val‖ := by
  have hX : X.val.IsHermitian := X.property
  have h := Matrix.frobenius_norm_mul X.val (Matrix.replicateCol Unit ⇑(hX.eigenvectorBasis i))
  rw [← Matrix.replicateCol_mulVec, hX.mulVec_eigenvectorBasis, Matrix.replicateCol_smul,
    norm_smul, Matrix.frobenius_norm_replicateCol, WithLp.toLp_ofLp,
    hX.eigenvectorBasis.orthonormal.1 i, mul_one, mul_one, Real.norm_eq_abs] at h
  exact h

/-- Dropping the nonpositive contribution bounds the upper Pucci sum. -/
theorem pucci_le_mul_frobenius (hl : 0 ≤ l) (hL : 0 ≤ L) (X : Sym n) :
    pucci L l X ≤ L * n * ‖X.val‖ := by
  have hX : X.val.IsHermitian := X.property
  have hsum : (∑ i, max (hX.eigenvalues i) 0) ≤ ∑ _ : Fin n, ‖X.val‖ := by
    refine Finset.sum_le_sum fun i _ => max_le ?_ (norm_nonneg _)
    exact (le_abs_self _).trans (abs_eigenvalue_le_frobenius X i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  unfold pucci
  dsimp only
  rw [mul_assoc]
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hl
    (Finset.sum_nonpos fun _ _ => min_le_right _ _))).trans (mul_le_mul_of_nonneg_left hsum hL)

/-- Ellipticity alone gives a uniform Lipschitz bound in the Frobenius norm. -/
theorem elliptic_abs_sub_le_mul_frobenius (hG : elliptic l L G) (hl : 0 ≤ l) (hL : 0 ≤ L)
    (X Y : Sym n) : |G X - G Y| ≤ L * n * ‖X.val - Y.val‖ := by
  refine abs_sub_le_iff.mpr ⟨(hG.2 X Y).2.trans (pucci_le_mul_frobenius hl hL (X - Y)), ?_⟩
  rw [norm_sub_rev]
  exact (hG.2 Y X).2.trans (pucci_le_mul_frobenius hl hL (Y - X))

/-- Entrywise form of the same estimate, making the choice of norm explicit. -/
theorem elliptic_abs_sub_le_mul_sqrt_sum_sq (hG : elliptic l L G) (hl : 0 ≤ l) (hL : 0 ≤ L)
    (X Y : Sym n) :
    |G X - G Y| ≤ L * n * Real.sqrt (∑ i, ∑ j, (X.val i j - Y.val i j) ^ 2) := by
  have h := elliptic_abs_sub_le_mul_frobenius hG hl hL X Y
  simpa only [Matrix.frobenius_norm_def, Matrix.sub_apply, Real.rpow_two, Real.norm_eq_abs,
    sq_abs, Real.sqrt_eq_rpow] using h

end EndpointFN.Foundation

end
