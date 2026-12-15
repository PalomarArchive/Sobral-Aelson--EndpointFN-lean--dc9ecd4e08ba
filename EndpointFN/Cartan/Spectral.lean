module

public import EndpointFN.Cartan.OffDiagonal
public import EndpointFN.Cartan.Triple

/-! # Sharp spectral comparison for the Cartan cubic

Take d to be the negative least eigenvalue. The two remaining eigendirections
provide the off-diagonal witness. For the converse inequality, work in the
eigenbasis of the unit matrix U. Every diagonal entry of the conjugated W
is bounded below by −d, so the scalar triple estimate applies.
-/

public section

open Matrix

namespace EndpointFN.Cartan

private theorem trace_rotate_pair (Q : unitary Mat) (A B : Mat) :
    (rotate Q A * rotate Q B).trace = (A*B).trace := by
  rw [← map_mul, trace_rotate]

private theorem trace_rotate_triple (Q : unitary Mat) (A B C : Mat) :
    (rotate Q A * rotate Q B * rotate Q C).trace = (A*B*C).trace := by
  rw [← map_mul, ← map_mul, trace_rotate]

private theorem trace_rotate_partial (Q : unitary Mat) (A X : Mat) :
    (rotate Q A * X).trace = (A * rotate (star Q) X).trace := by
  rw [← trace_rotate (star Q) (rotate Q A * X), map_mul, rotate_star_cancel]

private theorem rotated_witness (Q : unitary Mat) (w : Fin 3 → ℝ)
    {i j : Fin 3} (hij : i ≠ j) (X : Mat) :
    let W := rotate Q (realDiagonal w)
    ∃ Z : Mat, Z.IsHermitian ∧ Z.trace = 0 ∧ (Z*Z).trace.re = 1 ∧
      (W*Z).trace.re = 0 ∧ (X*Z).trace.re = 0 ∧ (W*Z*Z).trace.re * 2 = w i + w j := by
  intro W
  obtain ⟨Z, hZ, htr, hunit, horth, hX, heq⟩ :=
    exists_offdiagonal w hij (rotate (star Q) X)
  refine ⟨rotate Q Z, rotate_hermitian Q hZ, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [trace_rotate]
  · rwa [trace_rotate_pair]
  · unfold W
    rwa [trace_rotate_pair]
  · rw [← trace_rotate (star Q) (X * rotate Q Z), map_mul, rotate_star_cancel]
    exact hX
  · unfold W
    rwa [trace_rotate_triple]

/-- The sharp upper bound holds for every admissible U. It requires only
the lower bound −d on the eigenvalues of W. -/
theorem corrected_trace_bound (W : Mat) (ht : W.trace = 0) {d : ℝ}
    (hd : ∀ (P : unitary Mat) (i : Fin 3), -d ≤ ((rotate P W) i i).re)
    (U : Mat) (hU : U.IsHermitian) (htu : U.trace = 0) (hu : (U*U).trace.re = 1) :
    (U*U*W).trace.re - (2/3)*(U*U*U).trace.re * (U*W).trace.re ≤ d/2 := by
  obtain ⟨Q, u, he⟩ := diagonalize hU
  subst U
  let Y := rotate (star Q) W
  let x := fun i => (Y i i).re
  have htx : ∑ i, x i = 0 := by
    have hY : Y.trace = 0 := (trace_rotate _ W).trans ht
    simpa only [Matrix.trace, diag_apply, Complex.re_sum, Complex.zero_re, x] using
      congrArg Complex.re hY
  have ht₁ : ∑ i, u i = 0 := by
    rw [trace_rotate] at htu
    rw [← trace_realDiagonal, htu, Complex.zero_re]
  rw [trace_rotate_pair, trace_realDiagonal_sq] at hu
  have hx : ∀ i, -d ≤ x i := hd (star Q)
  have h := triple_corrected_bound u x ht₁ hu htx hx
  rw [trace_rotate_triple, trace_realDiagonal_cube, ← map_mul, trace_rotate_partial,
    trace_rotate_partial, realDiagonal_mul, trace_realDiagonal_mul, trace_realDiagonal_mul]
  simpa only [pow_two, x, Y] using h

/-- A common spectral parameter controls the norm, gives the exact constrained
witness, and bounds the corrected cubic trace on the full unit sphere. -/
theorem exists_spectral_bound (W : Mat) (hW : W.IsHermitian) (ht : W.trace = 0) :
    ∃ d : ℝ, 0 ≤ d ∧ (W*W).trace.re ≤ 12*d^2 ∧
      (∀ X : Mat, ∃ Z : Mat, Z.IsHermitian ∧ Z.trace = 0 ∧ (Z*Z).trace.re = 1 ∧
        (W*Z).trace.re = 0 ∧ (X*Z).trace.re = 0 ∧ (W*Z*Z).trace.re * 2 = d) ∧
      ∀ U : Mat, U.IsHermitian → U.trace = 0 → (U*U).trace.re = 1 →
        (U*U*W).trace.re - (2/3)*(U*U*U).trace.re * (U*W).trace.re ≤ d/2 := by
  obtain ⟨Q, w, he⟩ := diagonalize hW
  have ht₁ : ∑ i, w i = 0 := by
    rw [← trace_realDiagonal, ← trace_rotate Q, ← he, ht, Complex.zero_re]
  obtain ⟨d, hd, hnorm, hlo, i, j, hij, hsum⟩ := triple_minimum w ht₁
  refine ⟨d, hd, ?_, ?_, corrected_trace_bound W ht ?_⟩
  · rwa [he, trace_rotate_pair, trace_realDiagonal_sq]
  · intro X
    rw [he, ← hsum]
    exact rotated_witness Q w hij X
  intro P k
  rw [he]
  exact diagonal_entry_lower_rotate P Q hlo k

end EndpointFN.Cartan

end
