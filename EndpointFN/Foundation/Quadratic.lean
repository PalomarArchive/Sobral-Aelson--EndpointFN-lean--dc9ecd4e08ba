module

public import EndpointFN.Frozen.HasHessian
public import EndpointFN.Frozen.InFamily
import EndpointFN.Foundation.Pucci
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Algebra.Order.Star.Real

/-! # Quadratic barriers in Euclidean coordinates

The sign of the operator change agrees with the increasing ellipticity
convention in Definition 2.1.
-/

public section

open Set Filter
open scoped Topology RealInnerProductSpace

namespace EndpointFN.Foundation

variable {n : ℕ} {l L : ℝ} {F : Sym n → ℝ}

/-- The constant symmetric Hessian of a scalar multiple of squared distance to zero. -/
theorem has_hessian_quadratic (c : ℝ) (x : Point n) :
    has_hessian (fun y => c * ‖y‖ ^ 2) x ((2 * c) • (1 : Sym n)) := by
  have hc : ContDiff ℝ 2 (fun y : Point n => c * ‖y‖ ^ 2) :=
    contDiff_const.mul (contDiff_id.norm_sq ℝ)
  have hd : Differentiable ℝ (fun y : Point n => ‖y‖ ^ 2) :=
    differentiable_id.norm_sq ℝ
  have he : fderiv ℝ (fun y : Point n => c * ‖y‖ ^ 2) =
      fun y => (2 * c) • innerSL ℝ y := by
    ext y z
    rw [fderiv_const_mul (hd y), fderiv_norm_sq_apply]
    simp only [smul_apply, two_smul, add_apply, smul_eq_mul]
    ring
  refine ⟨Eventually.of_forall (hc.differentiable (by norm_num)), ?_, ?_⟩
  · exact (hc.fderiv_right (by norm_num : 1 + 1 ≤ (2 : WithTop ℕ∞))).differentiable
      (by norm_num) x
  intro i j
  rw [he]
  change ((2*c) • (1 : Matrix (Fin n) (Fin n) ℝ)) i j =
    fderiv ℝ ((2*c) • (innerSL ℝ (E := Point n) : Point n → Point n →L[ℝ] ℝ)) x _ _
  rw [fderiv_const_smul (innerSL ℝ (E := Point n)).differentiableAt,
    ContinuousLinearMap.fderiv, Matrix.smul_apply, smul_apply,
    smul_apply, Matrix.one_apply]
  change _ = (2*c) • ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j 1⟫
  congr 1
  simp [EuclideanSpace.inner_single_left, PiLp.single_apply]

/-- A uniform change in any positive dimension under an identity shift. -/
theorem elliptic_shift_lower (hF : elliptic l L F) (X : Sym n)
    {c : ℝ} (hc : 0 ≤ c) :
    l * (c * (n : ℝ)) ≤ F (X + c • (1 : Sym n)) - F X := by
  have hi : ((c • (1 : Sym n)).val).PosSemidef := Matrix.PosSemidef.one.smul hc
  have h := (elliptic_add_bounds hF X hi).1
  change l * Matrix.trace (c • (1 : Matrix (Fin n) (Fin n) ℝ)) ≤ _ at h
  rwa [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at h

theorem elliptic_shift_upper (hF : elliptic l L F) (X : Sym n)
    {c : ℝ} (hc : 0 ≤ c) :
    l * (c * (n : ℝ)) ≤ F X - F (X - c • (1 : Sym n)) := by
  simpa only [sub_add_cancel] using elliptic_shift_lower hF (X - c • (1 : Sym n)) hc

end EndpointFN.Foundation

end
