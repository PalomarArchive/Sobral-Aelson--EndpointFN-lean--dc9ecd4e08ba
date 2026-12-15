module

public import EndpointFN.Cartan.Parametrization

/-!
# Eight real coordinates for the Cartan example

A traceless Hermitian matrix has two free real diagonal entries and three
free complex entries above the diagonal. These coordinates determine the
dimension. The isometric parametrization still uses orthonormal coordinates
for the real trace pairing.
-/

public section
noncomputable section

open EndpointFN
open scoped RealInnerProductSpace

namespace EndpointFN.Cartan

private def coordinates : Mat →ₗ[ℝ] (Fin 8 → ℝ) where
  toFun A := ![(A 0 0).re, (A 1 1).re, (A 0 1).re, (A 0 1).im,
               (A 0 2).re, (A 0 2).im, (A 1 2).re, (A 1 2).im]
  map_add' := by
    intro A B
    funext i
    fin_cases i <;> simp
  map_smul' := by
    intro a A
    funext i
    fin_cases i <;> simp

private theorem zero_of_coordinates {A : Mat} (hA : A.IsHermitian) (ht : A.trace = 0)
    (hz : coordinates A = 0) : A = 0 := by
  have h00 : A 0 0 = 0 := Complex.ext (congrFun hz 0) (Complex.conj_eq_iff_im.mp (hA.apply 0 0))
  have h11 : A 1 1 = 0 := Complex.ext (congrFun hz 1) (Complex.conj_eq_iff_im.mp (hA.apply 1 1))
  have h22 : A 2 2 = 0 := by
    simpa only [Matrix.trace_fin_three, h00, h11, zero_add] using ht
  have h01 : A 0 1 = 0 := Complex.ext (congrFun hz 2) (congrFun hz 3)
  have h02 : A 0 2 = 0 := Complex.ext (congrFun hz 4) (congrFun hz 5)
  have h12 : A 1 2 = 0 := Complex.ext (congrFun hz 6) (congrFun hz 7)
  have h10 : A 1 0 = 0 := by rw [← hA.apply 1 0, h01, star_zero]
  have h20 : A 2 0 = 0 := by rw [← hA.apply 2 0, h02, star_zero]
  have h21 : A 2 1 = 0 := by rw [← hA.apply 2 1, h12, star_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h11, h22, h01, h02, h12, h10, h20, h21]

private theorem realize_coordinates (a : Fin 8 → ℝ) :
    ∃ A : Mat, A.IsHermitian ∧ A.trace = 0 ∧ coordinates A = a := by
  let u : ℂ := ⟨a 2, a 3⟩
  let v : ℂ := ⟨a 4, a 5⟩
  let w : ℂ := ⟨a 6, a 7⟩
  let A : Mat := !![(a 0 : ℂ),u,v; star u,(a 1 : ℂ),w; star v,star w,-((a 0 : ℂ) + a 1)]
  refine ⟨A, Matrix.IsHermitian.ext ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [A]
  · simp [Matrix.trace_fin_three, A]
  · funext i
    fin_cases i <;> rfl

/-- The real trace pairing is realized on exactly eight real coordinates. -/
theorem parametrization_eight :
    ∃ E : Point 8 →L[ℝ] Mat,
      (∀ x, (E x).IsHermitian ∧ (E x).trace = 0) ∧
      (∀ x y, (E x * E y).trace.re = ⟪x,y⟫) ∧
      (∀ M : Mat, M.IsHermitian → M.trace = 0 → ∃ x, E x = M) := by
  obtain ⟨n,_,E,hE,he,hsurj⟩ := exists_parametrization
  let T := coordinates.comp E.toLinearMap
  have hinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).mpr fun x hx => ?_
    have hz : E x = 0 := zero_of_coordinates (hE x).1 (hE x).2 hx
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [← he, hz, zero_mul, Matrix.trace_zero, Complex.zero_re]
  have honto : Function.Surjective T := by
    intro a
    obtain ⟨A,hA,ht,ha⟩ := realize_coordinates a
    obtain ⟨x,hx⟩ := hsurj A hA ht
    refine ⟨x,?_⟩
    change coordinates (E x) = a
    rw [hx, ha]
  have hn := (LinearEquiv.ofBijective T ⟨hinj,honto⟩).finrank_eq
  rw [finrank_euclideanSpace_fin, Module.finrank_fin_fun] at hn
  subst n
  exact ⟨E,hE,he,hsurj⟩

end EndpointFN.Cartan
end
end
