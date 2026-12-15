module

public import EndpointFN.Cartan.Basic
public import EndpointFN.Frozen.Point
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-!
# Trace cubic and its first two derivatives

Continuity and differentiation take place on Euclidean space. The matrix
algebra enters through the real trilinear form given by the trace of a product.
Cyclic invariance of the trace suffices for both derivative formulas.
-/

@[expose] public section
noncomputable section

open EndpointFN
open scoped ContDiff

namespace EndpointFN.Cartan

variable {n : ℕ} (E : Point n →L[ℝ] Mat)

/-- The cubic on the coordinates of a real matrix subspace. -/
def cubic (x : Point n) : ℝ := (E x * E x * E x).trace.re / 3

private def triple : Point n →L[ℝ] Point n →L[ℝ] Point n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => LinearMap.toContinuousLinearMap
        { toFun := fun y => LinearMap.toContinuousLinearMap
            { toFun := fun z => (E x * E y * E z).trace.re
              map_add' := by intros; simp [mul_add]
              map_smul' := by intros; simp }
          map_add' := by
            intro u v
            ext z
            change (E x * E (u + v) * E z).trace.re =
              (E x * E u * E z).trace.re + (E x * E v * E z).trace.re
            simp [mul_add, add_mul]
          map_smul' := by
            intro a u
            ext z
            change (E x * E (a • u) * E z).trace.re = a • (E x * E u * E z).trace.re
            simp }
      map_add' := by
        intro u v
        ext y z
        change (E (u + v) * E y * E z).trace.re =
          (E u * E y * E z).trace.re + (E v * E y * E z).trace.re
        simp [add_mul]
      map_smul' := by
        intro a u
        ext y z
        change (E (a • u) * E y * E z).trace.re = a • (E u * E y * E z).trace.re
        simp }

theorem contDiff_cubic : ContDiff ℝ ∞ (cubic E) :=
  (((triple E).contDiff.clm_apply contDiff_id).clm_apply contDiff_id).div_const 3

theorem cubic_smul (t : ℝ) (x : Point n) : cubic E (t • x) = t ^ 3 * cubic E x := by
  unfold cubic
  simp only [map_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re,
    smul_eq_mul]
  ring

private theorem derivative (x : Point n) : fderiv ℝ (cubic E) x = triple E x x := by
  let T := triple E
  have hid := hasFDerivAt_id (𝕜 := ℝ) x
  have hd := (T.hasFDerivAt.clm_apply hid).clm_apply hid
  have he : cubic E = fun y => (3 : ℝ)⁻¹ * T y y y := by
    funext y
    exact div_eq_inv_mul _ _
  simp only [id_eq] at hd
  rw [he, fderiv_const_mul hd.differentiableAt, hd.fderiv]
  ext z
  simp only [smul_apply, smul_eq_mul, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply]
  change (3 : ℝ)⁻¹ * ((E x * E x * E z).trace.re +
      ((E x * E z * E x).trace.re + (E z * E x * E x).trace.re)) =
    (E x * E x * E z).trace.re
  rw [Matrix.trace_mul_cycle (E z) (E x) (E x), Matrix.trace_mul_cycle (E x) (E z) (E x)]
  ring

theorem fderiv_cubic (x z : Point n) :
    fderiv ℝ (cubic E) x z = (E x * E x * E z).trace.re := by
  rw [derivative]
  rfl

theorem fderiv_fderiv_cubic (x z : Point n) :
    fderiv ℝ (fderiv ℝ (cubic E)) x z z = 2 * (E x * E z * E z).trace.re := by
  have he : fderiv ℝ (cubic E) = fun y => triple E y y := funext (derivative E)
  have hd := (triple E).hasFDerivAt.clm_apply (hasFDerivAt_id (𝕜 := ℝ) x)
  simp only [id_eq] at hd
  rw [he, hd.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply]
  change (E x * E z * E z).trace.re + (E z * E x * E z).trace.re =
    2 * (E x * E z * E z).trace.re
  rw [Matrix.trace_mul_cycle (E x) (E z) (E z), two_mul]

/-- A traceless Hermitian diagonal on which the cubic has value −2. -/
theorem exists_cubic_ne_zero
    (hsurj : ∀ M : Mat, M.IsHermitian → M.trace = 0 → ∃ x, E x = M) :
    ∃ x, cubic E x ≠ 0 := by
  let d : Fin 3 → ℂ := ![1,1,-2]
  have hd : (Matrix.diagonal d).IsHermitian := by
    apply Matrix.isHermitian_diagonal_iff.mpr
    intro i
    fin_cases i <;> norm_num [d, IsSelfAdjoint]
  have ht : (Matrix.diagonal d).trace = 0 := by
    norm_num [Matrix.trace_diagonal, Fin.sum_univ_three, d]
  obtain ⟨x,hx⟩ := hsurj (Matrix.diagonal d) hd ht
  refine ⟨x, ?_⟩
  rw [cubic, hx, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  norm_num [Fin.sum_univ_three, d]

end EndpointFN.Cartan
end
end
