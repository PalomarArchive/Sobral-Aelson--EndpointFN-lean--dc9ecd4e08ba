module

public import EndpointFN.Profile.RadialDeriv
public import EndpointFN.Frozen.HasHessian
import EndpointFN.Foundation.ClassicalContact
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring

/-! # Exact Hessian of a radial product

Differentiate the first derivative in two arbitrary directions. The mixed
formula gives the individual entries in the standard basis. Its diagonal
specialization records the radial and tangential parts separately.
-/

public section

open Filter
open scoped RealInnerProductSpace Topology

namespace EndpointFN.Profile

variable {n : ℕ} {x : Point n} {φ : ℝ → ℝ} {h : Point n → ℝ} {H K : Sym n}

private theorem line_snd_fderiv (hH : has_hessian h x H) (a b : Point n) :
    HasDerivAt (fun t : ℝ => fderiv ℝ h (x + t • a) b) (a.ofLp ⬝ᵥ H.val.mulVec b.ofLp) 0 := by
  have hd := hH.2.1.hasFDerivAt.comp_hasDerivAt_of_eq 0 (profile_line_deriv x a)
    (by simp)
  have he := hd.clm_apply (hasDerivAt_const (0 : ℝ) b)
  rw [map_zero, add_zero, Foundation.snd_fderiv_eq_dotProduct_mulVec hH] at he
  exact he

private theorem first_product_line (hx : x ≠ 0) (hφ : ContDiffAt ℝ 2 φ ‖x‖)
    (hH : has_hessian h x H) (a b : Point n) :
    let l := fun t : ℝ => x + t • a
    let ψ := fun y : Point n => φ ‖y‖
    (fun t => fderiv ℝ (fun y => h y * ψ y) (l t) b) =ᶠ[𝓝 0]
      (h ∘ l) * (fun t => fderiv ℝ ψ (l t) b) +
        (ψ ∘ l) * (fun t => fderiv ℝ h (l t) b) := by
  intro l ψ
  have ht : Tendsto l (𝓝 0) (𝓝 x) := by
    simpa only [zero_smul, add_zero] using (profile_line_deriv x a).continuousAt.tendsto
  filter_upwards [ht.eventually hH.1, ht.eventually (eventually_ne_nhds hx),
    ht.norm.eventually (hφ.eventually (by simp))] with t hh hn hc
  have hd : DifferentiableAt ℝ ψ (l t) :=
    (hc.differentiableAt (by norm_num)).comp _ (differentiableAt_id.norm ℝ hn)
  change fderiv ℝ (h*ψ) (l t) b = _
  rw [fderiv_mul hh hd]
  rfl

/-- Bilinear Hessian formula after subtracting the multiple of the original Hessian. -/
theorem radial_product_bilinear (hx : x ≠ 0) (hφ : ContDiffAt ℝ 2 φ ‖x‖)
    (hH : has_hessian h x H) (hK : has_hessian (fun y => h y * φ ‖y‖) x K)
    (a b : Point n) :
    let r := ‖x‖
    let e := r⁻¹ • x
    a.ofLp ⬝ᵥ (K - φ r • H).val.mulVec b.ofLp =
      fderiv ℝ h x a * deriv φ r * ⟪e,b⟫ + fderiv ℝ h x b * deriv φ r * ⟪e,a⟫ +
      h x * (deriv (deriv φ) r * ⟪e,a⟫ * ⟪e,b⟫ +
        deriv φ r / r * (⟪a,b⟫ - ⟪e,a⟫ * ⟪e,b⟫)) := by
  intro r e
  let ψ := fun y : Point n => φ ‖y‖
  have hc : DifferentiableAt ℝ φ ‖x‖ := hφ.differentiableAt (by norm_num)
  have hψ : DifferentiableAt ℝ ψ x := hc.comp x (differentiableAt_id.norm ℝ hx)
  have h₀ : x = x + (0 : ℝ) • a := by simp
  have hl := (hH.1.self_of_nhds.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (profile_line_deriv x a) h₀).mul (radial_snd_fderiv_line hx hφ a b)
  have hr := (hψ.hasFDerivAt.comp_hasDerivAt_of_eq 0 (profile_line_deriv x a) h₀).mul
    (line_snd_fderiv hH a b)
  have he := (line_snd_fderiv hK a b).unique
    ((hl.add hr).congr_of_eventuallyEq (first_product_line hx hφ hH a b))
  simp only [Function.comp_apply, zero_smul, add_zero, ψ, radial_fderiv_apply hx hc] at he
  change a.ofLp ⬝ᵥ (K.val - φ r • H.val).mulVec b.ofLp = _
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, he]
  unfold e r
  ring

/-- The quadratic form used to test the sign of the radial perturbation. -/
theorem radial_product_quadratic (hx : x ≠ 0) (hφ : ContDiffAt ℝ 2 φ ‖x‖)
    (hH : has_hessian h x H) (hK : has_hessian (fun y => h y * φ ‖y‖) x K)
    (z : Point n) :
    let r := ‖x‖
    let a := ⟪r⁻¹ • x,z⟫
    z.ofLp ⬝ᵥ (K - φ r • H).val.mulVec z.ofLp =
      2 * fderiv ℝ h x z * deriv φ r * a +
      h x * (deriv (deriv φ) r * a^2 + deriv φ r / r * (‖z‖^2 - a^2)) := by
  intro r a
  rw [radial_product_bilinear hx hφ hH hK z z, real_inner_self_eq_norm_sq]
  unfold a r
  ring

end EndpointFN.Profile

end
