module

public import EndpointFN.Frozen.HasHessian
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Classical Hessians of smooth tests

The symmetry argument and the derivative of a fixed evaluation both use the coordinates of `has_hessian` here.
-/

public section

namespace EndpointFN.Foundation

variable {n : ℕ} {U : Set (Point n)} {v : Point n → ℝ} {x : Point n} {H K : Sym n}

/-- Two classical Hessians at the same point agree entrywise. -/
theorem has_hessian_unique (hH : has_hessian v x H) (hK : has_hessian v x K) : H = K := by
  apply Subtype.ext
  exact Matrix.ext fun i j => (hH.2.2 i j).trans (hK.2.2 i j).symm

/-- A C² germ has a classical Hessian in the standard orthonormal coordinates. -/
theorem exists_has_hessian (hv : ContDiffAt ℝ 2 v x) : ∃ H : Sym n, has_hessian v x H := by
  let e : Fin n → Point n := fun i => EuclideanSpace.single i 1
  let M := Matrix.of fun i j => fderiv ℝ (fderiv ℝ v) x (e i) (e j)
  have hM : M.IsSymm := Matrix.IsSymm.ext fun i j =>
    (hv.isSymmSndFDerivAt (by norm_num)).eq (e j) (e i)
  have hself : IsSelfAdjoint M :=
    Matrix.isHermitian_iff_isSelfAdjoint.mp (Matrix.isHermitian_iff_isSymm.mpr hM)
  refine ⟨⟨M, hself⟩, ?_, (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt_one,
    fun _ _ => rfl⟩
  exact (hv.eventually (by simp)).mono fun _ hy => hy.differentiableAt (by norm_num)

/-- First partial derivatives of a C² test are C¹ on its open domain. -/
theorem contDiffOn_fderiv_single (hU : IsOpen U) (hv : ContDiffOn ℝ 2 v U) (i : Fin n) :
    ContDiffOn ℝ 1 (fun y => fderiv ℝ v y (EuclideanSpace.single i 1)) U :=
  (hv.fderiv_of_isOpen hU (m := 1) (by norm_num)).clm_apply contDiffOn_const

/-- Differentiating the i-th partial in direction j gives the (i, j) entry by symmetry. -/
theorem fderiv_single_fderiv_single_eq (hH : has_hessian v x H) (i j : Fin n) :
    fderiv ℝ (fun y => fderiv ℝ v y (EuclideanSpace.single i 1)) x
      (EuclideanSpace.single j 1) = H.val i j := by
  have hs : H.val.IsSymm := (Matrix.isHermitian_iff_isSelfAdjoint.mpr H.property).isSymm
  rw [fderiv_clm_apply hH.2.1 (differentiableAt_const (EuclideanSpace.single i 1)),
    fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply,
    ← hH.2.2 j i, hs.apply i j]

/-- Continuity is intrinsic to every field representing the classical Hessian on the open set. -/
theorem continuousOn_of_has_hessian (hU : IsOpen U) (hv : ContDiffOn ℝ 2 v U)
    {A : Point n → Sym n} (hA : ∀ x ∈ U, has_hessian v x (A x)) : ContinuousOn A U := by
  have hD := (hv.fderiv_of_isOpen hU (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen hU
    le_rfl
  apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
  change ContinuousOn (fun y i j => (A y).val i j) U
  refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
  exact ((hD.clm_apply (continuousOn_const (c := EuclideanSpace.single i 1))).clm_apply
    (continuousOn_const (c := EuclideanSpace.single j 1))).congr fun x hx => (hA x hx).2.2 i j

/-- The Hessian field of a C² test is determined and continuous on U.
Its values off U are arbitrary. -/
theorem exists_continuous_hessian (hU : IsOpen U) (hv : ContDiffOn ℝ 2 v U) :
    ∃ H : Point n → Sym n, ContinuousOn H U ∧ ∀ x ∈ U, has_hessian v x (H x) := by
  have hex : ∀ x ∈ U, ∃ M : Sym n, has_hessian v x M :=
    fun _ hx => exists_has_hessian (hv.contDiffAt (hU.mem_nhds hx))
  choose! A hA using hex
  exact ⟨A, continuousOn_of_has_hessian hU hv hA, hA⟩

end EndpointFN.Foundation

end
