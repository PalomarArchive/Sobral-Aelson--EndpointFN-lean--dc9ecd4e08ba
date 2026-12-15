module

public import EndpointFN.Frozen.HomogeneousSolution
public import EndpointFN.Frozen.Excess
import EndpointFN.Foundation.PerronTest
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! # Transferring a single operator's homogeneous estimate

The class in Remarks 4.2 and 5.2 need not contain the rescaled operator.
Divide the replacement by the positive amplitude, apply the original operator
estimate, and multiply back without changing its coefficient.
-/

public section
open Set Metric MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace EndpointFN.Endpoint

variable {n : ℕ} {F : Sym n → ℝ} {U : Set (Point n)} {h : Point n → ℝ} {c : ℝ}

theorem homogeneous_unscale (hc : 0 < c)
    (hh : homogeneous_solution (fun X => c * F (c⁻¹ • X)) U h) :
    homogeneous_solution F U (c⁻¹ • h) := by
  refine ⟨hh.1, continuousOn_const.mul hh.2.1, ?_⟩
  intro x hx v hv X hX
  have ht := hh.2.2 x hx _ (contDiffAt_const.mul hv) _
    (Foundation.has_hessian_const_mul hX c)
  have he : h - (fun y => c * v y) = fun y => c * ((c⁻¹ • h - v) y) := by
    funext y
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, mul_inv_cancel_left₀ hc.ne']
  simp only [he, inv_smul_smul₀ hc.ne'] at ht
  constructor
  · intro hm
    apply nonneg_of_mul_nonneg_right _ hc
    exact ht.1 (Filter.Eventually.mono hm fun _ hy => mul_le_mul_of_nonneg_left hy hc.le)
  · intro hm
    apply nonpos_of_mul_nonpos_right _ hc
    exact ht.2 (Filter.Eventually.mono hm fun _ hy => mul_le_mul_of_nonneg_left hy hc.le)

/-- Taking the affine infimum commutes with scaling by a positive constant. -/
theorem excess_smul_le (hc : 0 < c) (U : Set (Point n)) (h : Point n → ℝ) :
    excess U (c • h) ≤ ENNReal.ofReal c * excess U h := by
  unfold excess
  simp_rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top]
  refine le_iInf fun a => le_iInf fun b => iInf_le_of_le (c * a) (iInf_le_of_le (c • b) ?_)
  have he : (fun y => (c • h) y - (c * a + ⟪c • b, y⟫)) =
      c • (fun y => h y - (a + ⟪b, y⟫)) := by
    funext y
    simp only [Pi.smul_apply, smul_eq_mul, real_inner_smul_left, mul_sub, mul_add]
  rw [he, eLpNorm_const_smul, Real.enorm_of_nonneg hc.le]

theorem excess_smul (hc : 0 < c) (U : Set (Point n)) (h : Point n → ℝ) :
    excess U (c • h) = ENNReal.ofReal c * excess U h := by
  refine le_antisymm (excess_smul_le hc U h) ?_
  have h₁ := excess_smul_le (inv_pos.mpr hc) U (c • h)
  rw [inv_smul_smul₀ hc.ne', ENNReal.ofReal_inv_of_pos hc] at h₁
  apply (mul_le_mul_right h₁ (ENNReal.ofReal c)).trans
  rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hc).ne'
    ENNReal.ofReal_ne_top, one_mul]

theorem homogeneous_bound_rescale {α H : ℝ} (hc : 0 < c)
    (hdec : ∀ v : Point n → ℝ, (∃ M : ℝ, ∀ x ∈ ball (0 : Point n) 1, |v x| ≤ M) →
      homogeneous_solution F (ball 0 1) v → ∀ t : ℝ, 0 < t → t < 1 →
      excess (ball 0 t) v ≤ ENNReal.ofReal (H * t ^ (1 + α)) *
        eLpNorm v ⊤ (volume.restrict (ball 0 1)))
    (hb : ∃ M : ℝ, ∀ x ∈ ball (0 : Point n) 1, |h x| ≤ M)
    (hh : homogeneous_solution (fun X => c * F (c⁻¹ • X)) (ball 0 1) h)
    (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    excess (ball 0 t) h ≤ ENNReal.ofReal (H * t ^ (1 + α)) *
      eLpNorm h ⊤ (volume.restrict (ball 0 1)) := by
  obtain ⟨M,hM⟩ := hb
  have hv : ∃ K : ℝ, ∀ x ∈ ball (0 : Point n) 1, |(c⁻¹ • h) x| ≤ K := by
    refine ⟨c⁻¹ * M, fun x hx => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hc)]
    exact mul_le_mul_of_nonneg_left (hM x hx) (inv_pos.mpr hc).le
  have hbnd := hdec _ hv (homogeneous_unscale hc hh) t ht ht1
  have he := excess_smul hc (ball 0 t) (c⁻¹ • h)
  rw [smul_inv_smul₀ hc.ne'] at he
  rw [he]
  apply (mul_le_mul_right hbnd (ENNReal.ofReal c)).trans
  rw [mul_left_comm, ← Real.enorm_of_nonneg hc.le, ← eLpNorm_const_smul, smul_inv_smul₀ hc.ne']

end EndpointFN.Endpoint
end
