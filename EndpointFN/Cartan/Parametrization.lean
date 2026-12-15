module

public import EndpointFN.Cartan.Basic
public import EndpointFN.Frozen.Point

/-!
# Euclidean coordinates for traceless Hermitian matrices

Real orthonormal coordinates on a subspace of the nine complex entries
identify the Euclidean inner product with the real trace pairing. Two
independent traceless diagonals give the required dimension bound.
-/

public section
noncomputable section

open EndpointFN
open scoped RealInnerProductSpace

namespace EndpointFN.Cartan

private abbrev Entries := EuclideanSpace ℂ (Fin 3 × Fin 3)

private def assemble : Entries →ₗ[ℝ] Mat where
  toFun x := Matrix.of fun i j => x (i,j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def hermitianSpace : Submodule ℝ Entries where
  carrier := {x | (assemble x).IsHermitian ∧ (assemble x).trace = 0}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, map_zero]
    exact ⟨Matrix.isHermitian_zero, Matrix.trace_zero _ _⟩
  add_mem' := by
    intro x y hx hy
    rw [Set.mem_ofPred_eq, map_add, Matrix.trace_add, hx.2, hy.2, add_zero]
    exact ⟨hx.1.add hy.1, rfl⟩
  smul_mem' := by
    intro r x hx
    rw [Set.mem_ofPred_eq, map_smul, Matrix.trace_smul, hx.2, smul_zero]
    exact ⟨hx.1.smul (IsSelfAdjoint.all r), rfl⟩

private theorem trace_pair (x y : hermitianSpace) :
    (assemble x * assemble y).trace.re = ⟪x,y⟫ := by
  rw [Matrix.trace_mul_comm, Submodule.coe_inner, PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← x.property.1.apply j i]
  rfl

private theorem two_le_dim {n : ℕ} (E : Point n →L[ℝ] Mat)
    (hsurj : ∀ M : Mat, M.IsHermitian → M.trace = 0 → ∃ x, E x = M) : 2 ≤ n := by
  let a : Fin 3 → ℂ := ![1,0,-1]
  let b : Fin 3 → ℂ := ![0,1,-1]
  have ha : (Matrix.diagonal a).IsHermitian := by
    apply Matrix.isHermitian_diagonal_iff.mpr
    intro i
    fin_cases i <;> norm_num [a, IsSelfAdjoint]
  have hb : (Matrix.diagonal b).IsHermitian := by
    apply Matrix.isHermitian_diagonal_iff.mpr
    intro i
    fin_cases i <;> norm_num [b, IsSelfAdjoint]
  obtain ⟨v,hv⟩ := hsurj _ ha (by norm_num [Matrix.trace_diagonal, Fin.sum_univ_three, a])
  obtain ⟨w,hw⟩ := hsurj _ hb (by norm_num [Matrix.trace_diagonal, Fin.sum_univ_three, b])
  have hli : LinearIndependent ℝ ![v,w] := by
    refine linearIndependent_fin2.mpr ⟨?_,?_⟩
    · change w ≠ 0
      intro he
      rw [he, map_zero] at hw
      have h := congrArg (fun X : Mat => X 1 1) hw
      norm_num [b] at h
    · intro t
      change t • w ≠ v
      intro he
      have h := congrArg E he
      rw [map_smul, hw, hv] at h
      have h0 := congrArg (fun X : Mat => X 0 0) h
      norm_num [a, b] at h0
  simpa only [Fintype.card_fin, finrank_euclideanSpace_fin] using hli.fintype_card_le_finrank

/-- A Euclidean isometry onto the traceless Hermitian matrices with their trace pairing. -/
theorem exists_parametrization :
    ∃ n : ℕ, 2 ≤ n ∧ ∃ E : Point n →L[ℝ] Mat,
      (∀ x, (E x).IsHermitian ∧ (E x).trace = 0) ∧
      (∀ x y, (E x * E y).trace.re = ⟪x,y⟫) ∧
      (∀ M : Mat, M.IsHermitian → M.trace = 0 → ∃ x, E x = M) := by
  let n := Module.finrank ℝ hermitianSpace
  let e : Point n ≃ₗᵢ[ℝ] hermitianSpace := (stdOrthonormalBasis ℝ hermitianSpace).repr.symm
  let E : Point n →L[ℝ] Mat := LinearMap.toContinuousLinearMap
    (assemble.comp (hermitianSpace.subtype.comp e.toLinearEquiv.toLinearMap))
  have hsurj : ∀ M : Mat, M.IsHermitian → M.trace = 0 → ∃ x, E x = M := by
    intro M hM ht
    let z : Entries := WithLp.toLp 2 (fun ij : Fin 3 × Fin 3 => M ij.1 ij.2)
    have hz : z ∈ hermitianSpace := ⟨hM, ht⟩
    obtain ⟨x,hx⟩ := e.surjective ⟨z,hz⟩
    refine ⟨x,?_⟩
    change assemble (e x) = M
    rw [hx]
    rfl
  refine ⟨n,two_le_dim E hsurj,E,fun x => (e x).property,?_,hsurj⟩
  intro x y
  refine (trace_pair (e x) (e y)).trans ?_
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      ← e.map_add, e.norm_map, e.norm_map, e.norm_map]

end EndpointFN.Cartan
end
end
