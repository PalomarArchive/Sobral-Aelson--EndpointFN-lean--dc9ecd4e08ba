module

public import EndpointFN.Cartan.Basic
import Mathlib.Tactic.Ring

/-! # Traces in unitary coordinates

Write a Hermitian matrix in a unitary eigenbasis. In every other unitary
basis each diagonal entry is a convex combination of those eigenvalues.
-/

public section

open Matrix Unitary
open scoped ComplexConjugate

namespace EndpointFN.Cartan

@[expose] noncomputable def realDiagonal (w : Fin 3 → ℝ) : Mat :=
  diagonal fun i => (w i : ℂ)

@[expose] noncomputable def rotate (Q : unitary Mat) : Mat ≃⋆ₐ[ℂ] Mat :=
  conjStarAlgAut ℂ Mat Q

theorem diagonalize {W : Mat} (hW : W.IsHermitian) :
    ∃ (Q : unitary Mat) (w : Fin 3 → ℝ), W = rotate Q (realDiagonal w) := by
  refine ⟨hW.eigenvectorUnitary, hW.eigenvalues, ?_⟩
  simpa only [RCLike.ofReal_eq_complex_ofReal, Function.comp_def, rotate, realDiagonal] using
    hW.spectral_theorem

theorem trace_rotate (Q : unitary Mat) (X : Mat) : (rotate Q X).trace = X.trace := by
  rw [rotate, conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]

theorem rotate_star_cancel (Q : unitary Mat) (X : Mat) : rotate (star Q) (rotate Q X) = X := by
  rw [rotate, rotate, ← conjStarAlgAut_mul_apply, star_mul_self, map_one]
  rfl

theorem rotate_hermitian (Q : unitary Mat) {X : Mat} (hX : X.IsHermitian) :
    (rotate Q X).IsHermitian :=
  hX.isSelfAdjoint.map (rotate Q)

theorem trace_realDiagonal (w : Fin 3 → ℝ) : (realDiagonal w).trace.re = ∑ i, w i := by
  simp only [realDiagonal, trace_diagonal, Complex.re_sum, Complex.ofReal_re]

theorem realDiagonal_mul (u w : Fin 3 → ℝ) :
    realDiagonal u * realDiagonal w = realDiagonal (fun i => u i * w i) := by
  simp only [realDiagonal, diagonal_mul_diagonal, Complex.ofReal_mul]

theorem trace_realDiagonal_sq (w : Fin 3 → ℝ) :
    (realDiagonal w * realDiagonal w).trace.re = ∑ i, w i ^ 2 := by
  simp only [realDiagonal_mul, trace_realDiagonal, pow_two]

theorem trace_realDiagonal_cube (w : Fin 3 → ℝ) :
    (realDiagonal w * realDiagonal w * realDiagonal w).trace.re = ∑ i, w i ^ 3 := by
  rw [realDiagonal_mul, realDiagonal_mul, trace_realDiagonal]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem trace_realDiagonal_mul (w : Fin 3 → ℝ) (X : Mat) :
    (realDiagonal w * X).trace.re = ∑ i, w i * (X i i).re := by
  simp only [realDiagonal, Matrix.trace, diag_apply, Matrix.diagonal_mul, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem row_normSq_sum (Q : unitary Mat) (i : Fin 3) :
    ∑ j, Complex.normSq ((Q : Mat) i j) = 1 := by
  have hu : (Q : Mat) * star (Q : Mat) = 1 := Q.property.2
  have he := congrArg (fun A : Mat => (A i i).re) hu
  simpa only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.mul_conj, Complex.re_sum, Complex.ofReal_re,
    Matrix.one_apply_eq, Complex.one_re] using he

/-- A lower eigenvalue bound transfers to all diagonal entries. -/
theorem diagonal_entry_lower (Q : unitary Mat) {w : Fin 3 → ℝ} {a : ℝ}
    (ha : ∀ i, a ≤ w i) (i : Fin 3) : a ≤ ((rotate Q (realDiagonal w)) i i).re := by
  calc
    a = ∑ j, Complex.normSq ((Q : Mat) i j) * a := by
      rw [← Finset.sum_mul, row_normSq_sum, one_mul]
    _ ≤ ∑ j, Complex.normSq ((Q : Mat) i j) * w j :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ha j) (Complex.normSq_nonneg _)
    _ = _ := by
      rw [rotate, conjStarAlgAut_apply, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [realDiagonal, Matrix.mul_diagonal, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_apply, Complex.star_def, mul_right_comm, Complex.mul_conj,
        ← Complex.ofReal_mul, Complex.ofReal_re]

theorem diagonal_entry_lower_rotate (P Q : unitary Mat) {w : Fin 3 → ℝ} {a : ℝ}
    (ha : ∀ i, a ≤ w i) (i : Fin 3) :
    a ≤ ((rotate P (rotate Q (realDiagonal w))) i i).re := by
  rw [rotate, rotate, ← conjStarAlgAut_mul_apply]
  exact diagonal_entry_lower _ ha i

end EndpointFN.Cartan

end
