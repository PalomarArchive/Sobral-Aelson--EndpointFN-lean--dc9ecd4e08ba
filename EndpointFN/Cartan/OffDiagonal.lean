module

public import EndpointFN.Cartan.SpectralTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A two-dimensional space of Hermitian variations

A single complex off-diagonal entry gives two real parameters. One real
orthogonality equation therefore always leaves a unit vector. Its square
is half the projection onto the two selected coordinate axes.
-/

public section

open Matrix
open scoped ComplexConjugate

namespace EndpointFN.Cartan

private theorem orthogonal_pair (a b : ℝ) :
    ∃ x y : ℝ, x*x + y*y = 1/2 ∧ a*x + b*y = 0 := by
  by_cases h : a = 0 ∧ b = 0
  · exact ⟨1/2, 1/2, by norm_num, by rw [h.1, h.2]; ring⟩
  have hp : 0 < a^2 + b^2 := by
    by_cases ha : a = 0
    · exact add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero (fun hb => h ⟨ha, hb⟩))
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg b)
  let c := Real.sqrt (2*(a^2 + b^2))
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hs : c^2 = 2*(a^2 + b^2) := Real.sq_sqrt (by positivity)
  refine ⟨b/c, -a/c, ?_, ?_⟩
  · field_simp
    linarith only [hs]
  · field_simp
    ring

private theorem orthogonal_complex (a b : ℂ) :
    ∃ z : ℂ, Complex.normSq z = 1/2 ∧ (a*z + b*star z).re = 0 := by
  obtain ⟨x, y, hs, he⟩ := orthogonal_pair (a.re+b.re) (b.im-a.im)
  refine ⟨⟨x,y⟩, hs, ?_⟩
  simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im]
  linarith only [he]

private noncomputable def blockEntry (i j : Fin 3) (z : ℂ) : Mat :=
  single i j z + single j i (star z)

private theorem blockEntry_hermitian (i j : Fin 3) (z : ℂ) :
    (blockEntry i j z).IsHermitian := by
  rw [Matrix.IsHermitian, blockEntry, conjTranspose_add, conjTranspose_single,
    conjTranspose_single, star_star, add_comm]

private theorem blockEntry_trace {i j : Fin 3} (hij : i ≠ j) (z : ℂ) :
    (blockEntry i j z).trace = 0 := by
  rw [blockEntry, trace_add, trace_single_eq_of_ne _ _ _ hij,
    trace_single_eq_of_ne _ _ _ hij.symm, add_zero]

private theorem trace_mul_blockEntry (X : Mat) (i j : Fin 3) (z : ℂ) :
    (X * blockEntry i j z).trace = X j i * z + X i j * star z := by
  rw [blockEntry, mul_add, trace_add, trace_mul_single, trace_mul_single]
  rfl

private theorem blockEntry_sq {i j : Fin 3} (hij : i ≠ j) {z : ℂ}
    (hz : Complex.normSq z = 1/2) :
    blockEntry i j z * blockEntry i j z =
      single i i (1/2 : ℂ) + single j j (1/2 : ℂ) := by
  have hm : z * star z = (1/2 : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, hz]
    norm_num
  rw [blockEntry, add_mul, mul_add, mul_add, single_mul_single_of_ne _ _ _ _ hij.symm,
    single_mul_single_of_ne _ _ _ _ hij, single_mul_single_same,
    single_mul_single_same, mul_comm (star z) z, hm, zero_add, add_zero]

/-- The selected coordinates may be any two different indices. The extra
matrix X is unrestricted, since only one real linear condition is used. -/
theorem exists_offdiagonal (w : Fin 3 → ℝ) {i j : Fin 3} (hij : i ≠ j) (X : Mat) :
    ∃ Z : Mat, Z.IsHermitian ∧ Z.trace = 0 ∧ (Z*Z).trace.re = 1 ∧
      (realDiagonal w * Z).trace.re = 0 ∧ (X*Z).trace.re = 0 ∧
      (realDiagonal w * Z * Z).trace.re * 2 = w i + w j := by
  obtain ⟨z, hz, he⟩ := orthogonal_complex (X j i) (X i j)
  refine ⟨blockEntry i j z, blockEntry_hermitian i j z, blockEntry_trace hij z, ?_, ?_, ?_, ?_⟩
  · rw [blockEntry_sq hij hz, trace_add, trace_single_eq_same, trace_single_eq_same]
    norm_num
  · rw [trace_mul_blockEntry, realDiagonal, diagonal_apply_ne _ hij.symm,
      diagonal_apply_ne _ hij]
    simp
  · rwa [trace_mul_blockEntry]
  · rw [mul_assoc, blockEntry_sq hij hz, mul_add, trace_add,
      trace_mul_single, trace_mul_single, realDiagonal, diagonal_apply_eq, diagonal_apply_eq]
    change ((w i : ℂ) * (1/2) + (w j : ℂ) * (1/2)).re * 2 = _
    norm_num
    ring

end EndpointFN.Cartan

end
