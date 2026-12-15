module

public import EndpointFN.Frozen.Point
public import EndpointFN.Foundation.Pucci
import Mathlib.Tactic.Ring

/-! # Linear functionals supporting the Pucci operators

For the spectral formula in §2, the maximal value is attained by
assigning the upper weight to positive eigenvalues and the lower weight to negative
ones. In any other orthonormal basis the coefficient of each eigenvalue is a convex
combination of the prescribed weights, by Parseval's identity.
-/

public section

open Set
open scoped RealInnerProductSpace

namespace EndpointFN.Foundation

variable {n : ℕ} {l L : ℝ}

private theorem diagonalize_eigenvector {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (j : Fin n) :
    M.toEuclideanLin (hM.eigenvectorBasis j) = hM.eigenvalues j • hM.eigenvectorBasis j := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, hM.mulVec_eigenvectorBasis,
    WithLp.toLp_smul, WithLp.toLp_ofLp]

/-- Expand a real quadratic form in an orthonormal eigenbasis. -/
theorem inner_toEuclideanLin_eq_sum {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (v : Point n) :
    ⟪M.toEuclideanLin v, v⟫ = ∑ j, ⟪hM.eigenvectorBasis j, v⟫ ^ 2 * hM.eigenvalues j := by
  let e := hM.eigenvectorBasis
  calc
    _ = ⟪M.toEuclideanLin (∑ j, ⟪e j, v⟫ • e j), v⟫ := by rw [e.sum_repr']
    _ = _ := by
      rw [map_sum, sum_inner]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, diagonalize_eigenvector hM, real_inner_smul_left, real_inner_smul_left]
      ring

private theorem weighted_sq_mem_Icc (b : OrthonormalBasis (Fin n) ℝ (Point n))
    {c : Fin n → ℝ} (hc : ∀ i, c i ∈ Icc l L) {v : Point n} (hv : ‖v‖ = 1) :
    (∑ i, c i * ⟪v, b i⟫ ^ 2) ∈ Icc l L := by
  have he (a : ℝ) : (∑ i, a * ⟪v, b i⟫ ^ 2) = a := by
    rw [← Finset.mul_sum, b.sum_sq_inner_left, hv, one_pow, mul_one]
  constructor
  · exact (he l).symm.trans_le (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hc i).1 (sq_nonneg _))
  · exact (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hc i).2 (sq_nonneg _)).trans_eq (he L)

private theorem weight_mul_le {c : ℝ} (hc : c ∈ Icc l L) (t : ℝ) :
    c * t ≤ L * max t 0 + l * min t 0 := by
  rcases le_total 0 t with h | h
  · rw [max_eq_left h, min_eq_right h, mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_right hc.2 h
  · rw [max_eq_right h, min_eq_left h, mul_zero, zero_add]
    exact mul_le_mul_of_nonpos_right hc.1 h

/-- Every diagonal linear functional with admissible weights lies below the maximal Pucci sum. -/
theorem weighted_diagonal_le_pucci (X : Sym n) (b : OrthonormalBasis (Fin n) ℝ (Point n))
    {c : Fin n → ℝ} (hc : ∀ i, c i ∈ Icc l L) :
    (∑ i, c i * ⟪X.val.toEuclideanLin (b i), b i⟫) ≤ pucci L l X := by
  have hX : X.val.IsHermitian := X.property
  simp_rw [inner_toEuclideanLin_eq_sum hX, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold pucci
  dsimp only
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  exact weight_mul_le (weighted_sq_mem_Icc b hc (hX.eigenvectorBasis.norm_eq_one j)) _

/-- The eigenbasis and an endpoint weight for each index attain the maximal Pucci sum. -/
theorem exists_weighted_diagonal_eq_pucci (hlL : l ≤ L) (X : Sym n) :
    ∃ (b : OrthonormalBasis (Fin n) ℝ (Point n)) (c : Fin n → ℝ),
      (∀ i, c i ∈ Icc l L) ∧
      (∑ i, c i * ⟪X.val.toEuclideanLin (b i), b i⟫) = pucci L l X := by
  have hX : X.val.IsHermitian := X.property
  let e := hX.eigenvalues
  let c := fun i => if 0 ≤ e i then L else l
  refine ⟨hX.eigenvectorBasis, c, fun i => ?_, ?_⟩
  · by_cases hi : 0 ≤ e i
    · rw [show c i = L from ite_eq_left hi]
      exact right_mem_Icc.mpr hlL
    · rw [show c i = l from ite_eq_right hi]
      exact left_mem_Icc.mpr hlL
  unfold pucci
  dsimp only
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [diagonalize_eigenvector hX, real_inner_smul_left, real_inner_self_eq_norm_sq,
    OrthonormalBasis.norm_eq_one, one_pow, mul_one]
  change c i * e i = L * max (e i) 0 + l * min (e i) 0
  by_cases hi : 0 ≤ e i
  · rw [show c i = L from ite_eq_left hi, max_eq_left hi, min_eq_right hi, mul_zero, add_zero]
  · rw [show c i = l from ite_eq_right hi, max_eq_right (le_of_not_ge hi),
      min_eq_left (le_of_not_ge hi), mul_zero, zero_add]

/-- The maximal Pucci operator is subadditive, including for noncommuting matrices. -/
theorem pucci_triangle (hlL : l ≤ L) (X Y : Sym n) :
    pucci L l (X + Y) ≤ pucci L l X + pucci L l Y := by
  obtain ⟨b, c, hc, he⟩ := exists_weighted_diagonal_eq_pucci hlL (X + Y)
  rw [← he]
  change (∑ i, c i * ⟪(X.val + Y.val).toEuclideanLin (b i), b i⟫) ≤ _
  simp only [map_add, LinearMap.add_apply, inner_add_left, mul_add, Finset.sum_add_distrib]
  exact add_le_add (weighted_diagonal_le_pucci X b hc) (weighted_diagonal_le_pucci Y b hc)

end EndpointFN.Foundation

end
