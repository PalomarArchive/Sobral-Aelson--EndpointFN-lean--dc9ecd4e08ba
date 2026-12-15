module

public import EndpointFN.Frozen.HasHessian
import EndpointFN.Foundation.ClassicalContact
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring

/-! # Symmetric endomorphisms and quadratic tests

We take the entries in the order used in `has_hessian`. Symmetry identifies this
matrix with the matrix of the endomorphism in the standard basis. The differentiation
argument applies the bilinear formula to an unperturbed quadratic at any point.
-/

@[expose] public section
noncomputable section

open Filter
open scoped RealInnerProductSpace

namespace EndpointFN.Foundation

variable {n : ℕ} {A : Point n →L[ℝ] Point n}

/-- Matrix of a symmetric endomorphism, with the first index specifying the input vector. -/
def matrixOfSymmetric {n : ℕ} (A : Point n →L[ℝ] Point n)
    (hA : ∀ v w, ⟪A v, w⟫ = ⟪A w, v⟫) : Sym n :=
  let e := fun i : Fin n => EuclideanSpace.single i (1 : ℝ)
  let M := Matrix.of fun i j => ⟪A (e i), e j⟫
  have hs : M.IsSymm := Matrix.IsSymm.ext fun i j => hA (e j) (e i)
  ⟨M, (Matrix.isHermitian_iff_isSymm.mpr hs).isSelfAdjoint⟩

theorem matrixOfSymmetric_apply (hA : ∀ v w, ⟪A v, w⟫ = ⟪A w, v⟫) (i j : Fin n) :
    (matrixOfSymmetric A hA).val i j =
      ⟪A (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫ := rfl

/-- In the usual column convention the same matrix represents A. -/
theorem matrixOfSymmetric_eq_toMatrix (hA : ∀ v w, ⟪A v, w⟫ = ⟪A w, v⟫) :
    (matrixOfSymmetric A hA).val =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis A.toLinearMap := by
  apply Matrix.ext
  intro i j
  rw [matrixOfSymmetric_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_apply, hA]
  exact real_inner_comm _ _

/-- The quadratic test used at a Peano contact is globally C². -/
theorem contDiff_symmetric_quadratic (A : Point n →L[ℝ] Point n) (b : ℝ) (p x₀ : Point n) :
    ContDiff ℝ 2 (fun y => b + ⟪p, y - x₀⟫ + (1 / 2 : ℝ) * ⟪A (y - x₀), y - x₀⟫) := by
  have hs : ContDiff ℝ 2 (fun y : Point n => y - x₀) := contDiff_id.sub contDiff_const
  exact (contDiff_const.add (contDiff_const.inner ℝ hs)).add
    (contDiff_const.mul ((A.contDiff.comp hs).inner ℝ hs))

/-- The first derivative is affine with constant derivative represented by A. -/
theorem symmetric_quadratic_derivatives (hA : ∀ v w, ⟪A v, w⟫ = ⟪A w, v⟫)
    (b : ℝ) (p x₀ x : Point n) :
    let q := fun y => b + ⟪p, y - x₀⟫ + (1 / 2 : ℝ) * ⟪A (y - x₀), y - x₀⟫
    let B : Point n →L[ℝ] Point n →L[ℝ] ℝ := (innerSL ℝ).comp A
    HasFDerivAt q (innerSL ℝ p + B (x - x₀)) x ∧ HasFDerivAt (fderiv ℝ q) B x := by
  intro q B
  have hshift (y : Point n) : HasFDerivAt (fun z => z - x₀) (ContinuousLinearMap.id ℝ (Point n)) y :=
    (hasFDerivAt_id y).sub_const x₀
  have hD (y : Point n) : HasFDerivAt q (innerSL ℝ p + B (y - x₀)) y := by
    have hlin := (innerSL ℝ p).hasFDerivAt.comp y (hshift y)
    have hquad := B.hasFDerivAt_of_bilinear (hshift y) (hshift y)
    refine ((hlin.const_add b).add (hquad.const_mul (1 / 2 : ℝ))).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro z
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.precompR_apply,
      ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply, smul_eq_mul]
    change ⟪p, z⟫ + (1 / 2) * (⟪A (y - x₀), z⟫ + ⟪A z, y - x₀⟫) =
      ⟪p, z⟫ + ⟪A (y - x₀), z⟫
    rw [hA z (y - x₀)]
    ring
  refine ⟨hD x, ?_⟩
  have he : fderiv ℝ q = fun y => innerSL ℝ p + B (y - x₀) := funext fun y => (hD y).fderiv
  rw [he]
  have hB := (B.hasFDerivAt.comp x (hshift x)).const_add (innerSL ℝ p)
  rw [ContinuousLinearMap.comp_id] at hB
  exact hB

/-- A quadratic with symmetric coefficient A has the same classical Hessian everywhere. -/
theorem has_hessian_symmetric_quadratic (hA : ∀ v w, ⟪A v, w⟫ = ⟪A w, v⟫)
    (b : ℝ) (p x₀ x : Point n) :
    has_hessian (fun y => b + ⟪p, y - x₀⟫ + (1 / 2 : ℝ) * ⟪A (y - x₀), y - x₀⟫)
      x (matrixOfSymmetric A hA) := by
  have hD := (symmetric_quadratic_derivatives hA b p x₀ x).2
  refine ⟨Eventually.of_forall (fun y =>
    (symmetric_quadratic_derivatives hA b p x₀ y).1.differentiableAt), hD.differentiableAt, ?_⟩
  intro i j
  rw [hD.fderiv]
  rfl

/-- The full bilinear form agrees with matrix multiplication on coordinate vectors. -/
theorem dotProduct_matrixOfSymmetric_mulVec (hA : ∀ v w, ⟪A v, w⟫ = ⟪A w, v⟫)
    (v w : Point n) :
    v.ofLp ⬝ᵥ (matrixOfSymmetric A hA).val.mulVec w.ofLp = ⟪A v, w⟫ := by
  rw [← snd_fderiv_eq_dotProduct_mulVec (has_hessian_symmetric_quadratic hA 0 0 0 0),
    (symmetric_quadratic_derivatives hA 0 0 0 0).2.fderiv]
  rfl

end EndpointFN.Foundation

end
end
