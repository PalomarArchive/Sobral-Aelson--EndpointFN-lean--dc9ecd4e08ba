module

public import EndpointFN.Frozen.Point
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # First and second derivatives of a radial multiplier

Differentiate the squared norm to get the radial projection, and differentiate
that projection along an arbitrary line to recover the tangential term.
-/

public section

open Filter
open scoped RealInnerProductSpace Topology

namespace EndpointFN.Profile

variable {n : ℕ} {x : Point n} {φ : ℝ → ℝ}

theorem profile_line_deriv (x a : Point n) :
    HasDerivAt (fun t : ℝ => x + t • a) a 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const a).const_add x

private theorem norm_line_deriv (hx : x ≠ 0) (a : Point n) :
    HasDerivAt (fun t : ℝ => ‖x + t • a‖) ⟪‖x‖⁻¹ • x,a⟫ 0 := by
  let ρ := fun t : ℝ => ‖x + t • a‖
  have hd : HasDerivAt ρ (deriv ρ 0) 0 :=
    ((profile_line_deriv x a).differentiableAt.norm ℝ (by simpa using hx)).hasDerivAt
  have h := (hd.mul hd).unique (by
    simpa only [ρ, pow_two, zero_smul, add_zero] using!
      (profile_line_deriv x a).norm_sq :
    HasDerivAt (ρ*ρ) (2 * ⟪x,a⟫) 0)
  have h₀ : ρ 0 = ‖x‖ := by simp [ρ]
  rw [h₀] at h
  have he : deriv ρ 0 = ⟪‖x‖⁻¹ • x,a⟫ := by
    rw [real_inner_smul_left, ← div_eq_inv_mul, eq_div_iff (norm_ne_zero_iff.mpr hx)]
    linarith only [h]
  rwa [← he]

theorem radial_fderiv_apply (hx : x ≠ 0) (hφ : DifferentiableAt ℝ φ ‖x‖) (a : Point n) :
    fderiv ℝ (fun y : Point n => φ ‖y‖) x a = deriv φ ‖x‖ * ⟪‖x‖⁻¹ • x,a⟫ := by
  have hf : DifferentiableAt ℝ (fun y : Point n => φ ‖y‖) x :=
    hφ.comp x (differentiableAt_id.norm ℝ hx)
  have h₀ : x = x + (0 : ℝ) • a := by simp
  have hd := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 (profile_line_deriv x a) h₀
  exact hd.unique (hφ.hasDerivAt.comp_of_eq 0 (norm_line_deriv hx a)
    (congrArg norm h₀))

private theorem projection_line_deriv (hx : x ≠ 0) (a b : Point n) :
    HasDerivAt (fun t : ℝ => ⟪‖x + t • a‖⁻¹ • (x + t • a),b⟫)
      ((⟪a,b⟫ - ⟪‖x‖⁻¹ • x,a⟫ * ⟪‖x‖⁻¹ • x,b⟫) / ‖x‖) 0 := by
  have hp := norm_ne_zero_iff.mpr hx
  have hi := (profile_line_deriv x a).inner ℝ (hasDerivAt_const (0 : ℝ) b)
  have hd := hi.div (norm_line_deriv hx a) (by simpa using hp)
  simp only [zero_smul, add_zero, inner_zero_right, zero_add] at hd
  have he : (⟪a,b⟫ * ‖x‖ - ⟪x,b⟫ * ⟪‖x‖⁻¹ • x,a⟫) / ‖x‖ ^ 2 =
      (⟪a,b⟫ - ⟪‖x‖⁻¹ • x,a⟫ * ⟪‖x‖⁻¹ • x,b⟫) / ‖x‖ := by
    rw [real_inner_smul_left, real_inner_smul_left]
    field_simp
  rw [he] at hd
  apply hd.congr_of_eventuallyEq
  exact Eventually.of_forall fun t => by simp only [Pi.div_apply, real_inner_smul_left, div_eq_inv_mul]

theorem radial_snd_fderiv_line (hx : x ≠ 0) (hφ : ContDiffAt ℝ 2 φ ‖x‖) (a b : Point n) :
    let r := ‖x‖
    let e := r⁻¹ • x
    HasDerivAt (fun t : ℝ => fderiv ℝ (fun y : Point n => φ ‖y‖) (x + t • a) b)
      (deriv (deriv φ) r * ⟪e,a⟫ * ⟪e,b⟫ + deriv φ r / r * (⟪a,b⟫ - ⟪e,a⟫ * ⟪e,b⟫)) 0 := by
  intro r e
  have ha := norm_line_deriv hx a
  have h₀ : x = x + (0 : ℝ) • a := by simp
  have hdφ : ContDiffAt ℝ 1 (deriv φ) ‖x‖ := hφ.derivWithin (by norm_num)
  have hc := (hdφ.differentiableAt one_ne_zero).hasDerivAt.comp_of_eq 0 ha (congrArg norm h₀)
  have hd := hc.mul (projection_line_deriv hx a b)
  simp only [Function.comp_apply, zero_smul, add_zero] at hd
  have ht : Tendsto (fun t : ℝ => x + t • a) (𝓝 0) (𝓝 x) :=
    by simpa only [zero_smul, add_zero] using (profile_line_deriv x a).continuousAt.tendsto
  have he : (fun t : ℝ => fderiv ℝ (fun y : Point n => φ ‖y‖) (x + t • a) b) =ᶠ[𝓝 0]
      (deriv φ ∘ (fun t : ℝ => ‖x + t • a‖)) *
        (fun t : ℝ => ⟪‖x + t • a‖⁻¹ • (x + t • a),b⟫) := by
    filter_upwards [ht.eventually (eventually_ne_nhds hx),
      (ht.norm.eventually (hφ.eventually (by simp)))] with t hne hc
    exact radial_fderiv_apply hne (hc.differentiableAt (by norm_num)) b
  convert hd.congr_of_eventuallyEq he using 1
  unfold e r
  ring

end EndpointFN.Profile

end
