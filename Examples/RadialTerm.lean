module

public import EndpointFN.Frozen.HasHessian
import EndpointFN.Profile.RadialHessian
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The radial Hessian on the unit sphere and its weighted variation -/

public section

open EndpointFN
open scoped RealInnerProductSpace

namespace SignedExample

/-- The quadratic form of the Hessian of the three-halves power of the radius. -/
theorem radial_form {n : ℕ} {x z : Point n} {R : Sym n} (hx : ‖x‖ = 1) (hz : ‖z‖ = 1)
    (hR : has_hessian (fun y : Point n => ‖y‖ ^ (3/2 : ℝ)) x R) :
    z.ofLp ⬝ᵥ R.val.mulVec z.ofLp = 3/2 - (3/4) * ⟪x,z⟫ ^ 2 := by
  have hx0 : x ≠ 0 := norm_pos_iff.mp (hx.symm ▸ zero_lt_one)
  let φ := fun r : ℝ => r ^ (3/2 : ℝ)
  have hφ : ContDiffAt ℝ 2 φ ‖x‖ :=
    Real.contDiffAt_rpow_const_of_ne (norm_ne_zero_iff.mpr hx0)
  have h₁ : deriv φ 1 = 3/2 := by
    unfold φ
    rw [Real.deriv_rpow_const, Real.one_rpow, mul_one]
  have h₂ : deriv (deriv φ) 1 = 3/4 := by
    unfold φ
    rw [Real.deriv_rpow_const', deriv_const_mul_field, Real.deriv_rpow_const, Real.one_rpow]
    norm_num
  have hC : has_hessian (fun _ : Point n => (1 : ℝ)) x 0 := by
    refine ⟨Filter.Eventually.of_forall fun _ => differentiableAt_const _, ?_, ?_⟩
    · rw [fderiv_fun_const]
      exact differentiableAt_const _
    · intro i j
      rw [fderiv_fun_const, fderiv_zero]
      rfl
  have hK : has_hessian (fun y : Point n => 1 * φ ‖y‖) x R := by
    simpa only [one_mul] using hR
  have hq := Profile.radial_product_quadratic hx0 hφ hC hK z
  dsimp only at hq
  rw [hx, hz, inv_one, one_smul, smul_zero, sub_zero, h₁, h₂, fderiv_const_apply,
    zero_apply] at hq
  rw [hq]
  ring

/-- The degree-one extension of the radial quadratic form has Lipschitz constant 3. -/
theorem radial_separation {n : ℕ} {u v z : Point n}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hz : ‖z‖ = 1)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    -(3 : ℝ) * ‖a • u - b • v‖ ≤
      a * (3/2 - (3/4) * ⟪u,z⟫ ^ 2) - b * (3/2 - (3/4) * ⟪v,z⟫ ^ 2) := by
  have h₁ : |a - b| ≤ ‖a • u - b • v‖ := by
    simpa only [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, hu, hv, mul_one]
      using abs_norm_sub_norm_le (a • u) (b • v)
  have h₂ : (a + b) * ‖u - v‖ ≤ 2 * ‖a • u - b • v‖ := by
    apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (norm_nonneg _))
    have he : (2 * ‖a • u - b • v‖) ^ 2 =
        ((a + b) * ‖u - v‖) ^ 2 + ((a - b) * ‖u + v‖) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, norm_sub_sq_real, norm_sub_sq_real, norm_add_sq_real,
        norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, hu, hv,
        real_inner_smul_left, real_inner_smul_right]
      ring
    rw [he]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hs : |⟪u,z⟫| ≤ 1 := by
    simpa only [hu, hz, one_mul] using abs_real_inner_le_norm u z
  have ht : |⟪v,z⟫| ≤ 1 := by
    simpa only [hv, hz, one_mul] using abs_real_inner_le_norm v z
  have hd : ⟪u,z⟫ ^ 2 - ⟪v,z⟫ ^ 2 ≤ 2 * ‖u - v‖ := by
    rw [sq_sub_sq]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, ← inner_sub_left]
    have hplus : |⟪u,z⟫ + ⟪v,z⟫| ≤ 2 := by linarith only [abs_add_le ⟪u,z⟫ ⟪v,z⟫, hs, ht]
    have hminus : |⟪u - v,z⟫| ≤ ‖u - v‖ := by
      simpa only [hz, mul_one] using abs_real_inner_le_norm (u - v) z
    exact mul_le_mul hplus hminus (abs_nonneg _) (by norm_num)
  have hcoef : 0 ≤ 4 - (⟪u,z⟫ ^ 2 + ⟪v,z⟫ ^ 2) := by
    have hs' := pow_le_pow_left₀ (abs_nonneg _) hs 2
    have ht' := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs] at hs' ht'
    linarith only [hs', ht']
  have h₃ := mul_le_mul_of_nonneg_right (abs_le.mp h₁).1 hcoef
  have h₄ := mul_le_mul_of_nonneg_left hd (add_nonneg ha hb)
  have h₅ := mul_nonneg (norm_nonneg (a • u - b • v))
    (add_nonneg (sq_nonneg ⟪u,z⟫) (sq_nonneg ⟪v,z⟫))
  linarith only [h₂, h₃, h₄, h₅]

end SignedExample
