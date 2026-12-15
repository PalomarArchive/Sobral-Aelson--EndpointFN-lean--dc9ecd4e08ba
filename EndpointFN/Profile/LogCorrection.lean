module

public import EndpointFN.Profile.AngularCone
public import EndpointFN.Profile.RadialHessian
import EndpointFN.Profile.ProfileScaling
import EndpointFN.Profile.LogDerivatives
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Exact logarithmic Hessian correction at each nonzero point

Scale from half the unit direction to x, keeping the mixed terms and the
second radial derivative. The remaining dimensionless perturbation is
(m−1)/L(r), including its zero value when m=1.
-/

public section
open Set Metric Filter
open scoped Topology RealInnerProductSpace ContDiff
namespace EndpointFN.Profile

variable {n : ℕ} {α : ℝ} {h v : Point n → ℝ} {x : Point n} {H K : Sym n}

theorem hessian_congr_germ (he : v =ᶠ[𝓝 x] h) (hK : has_hessian v x K) :
    has_hessian h x K := by
  refine ⟨?_, hK.2.1.congr_of_eventuallyEq (he.symm.fderiv (𝕜 := ℝ)), ?_⟩
  · filter_upwards [hK.1, eventually_eventually_nhds.mpr he] with y hd he'
    exact hd.congr_of_eventuallyEq (EventuallyEq.symm he')
  intro i j
  rw [hK.2.2 i j, (he.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]

private theorem log_scale_algebra (m α t a D A b r Z : ℝ) (hr : 0 < r) :
    2 * ((2 * r) ^ α * D) * (-(m * b) / r) * a +
      ((2 * r) ^ (1 + α) * A) *
        (m * b * (1 + t) / r ^ 2 * a ^ 2 + -(m * b) / r / r * (Z - a ^ 2)) =
    (m * 2 ^ (1 + α) * r ^ (α - 1) * b) * (-D * a + A * ((2 + t) * a ^ 2 - Z)) := by
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_add (by positivity : 0 < 2 * r),
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le, Real.rpow_one, Real.rpow_one,
    Real.rpow_sub_one hr.ne']
  field_simp
  ring

theorem log_correction (hh : ContDiffOn ℝ ∞ h (ball 0 1 \ {0}))
    (hhom : ∀ (t : ℝ) (x : Point n), 0 < t → x ∈ ball 0 1 \ {0} → t • x ∈ ball 0 1 \ {0} →
      h (t • x) = t ^ (1 + α) * h x)
    (m : ℝ) (hx : x ∈ ball (0 : Point n) 1 \ {0})
    (hH : has_hessian h x H)
    (hK : has_hessian (fun y => h y * (1 + Real.log (1 / ‖y‖)) ^ m) x K)
    (z : Point n) :
    let r := ‖x‖
    let d := r⁻¹ • x
    let L := 1 + Real.log (1 / r)
    z.ofLp ⬝ᵥ (K - (L ^ m) • H).val.mulVec z.ofLp =
      (m * 2 ^ (1 + α) * r ^ (α - 1) * L ^ (m - 1)) *
        angularForm h d ((m - 1) / L) z := by
  intro r d L
  have hr : 0 < r := norm_pos_iff.mpr hx.2
  have hr1 : r < 1 := mem_ball_zero_iff.mp hx.1
  have hd : ‖d‖ = 1 := by
    rw [show d = r⁻¹ • x from rfl, norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
    exact inv_mul_cancel₀ hr.ne'
  let y := (1/2 : ℝ) • d
  have hy : y ∈ ball (0 : Point n) 1 \ {0} := half_sphere_mem (by
    rw [show y = (1/2 : ℝ) • d from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num),hd,mul_one])
  have hxy : (2*r) • y = x := by
    unfold y d
    rw [smul_smul, smul_smul, show 2 * r * (1 / 2) * r⁻¹ = 1 by field_simp, one_smul]
  have hs : 0 < 2 * r := by positivity
  have hmem : (2*r) • y ∈ ball (0 : Point n) 1 \ {0} := hxy.symm ▸ hx
  have hv := hhom _ _ hs hy hmem
  have hD := profile_fderiv_smul hh hhom hs hy hmem
  rw [hxy] at hv hD
  have hφ := (contDiffOn_log_power m).contDiffAt (isOpen_Ioo.mem_nhds ⟨hr,hr1⟩)
  have hq := radial_product_quadratic hx.2 hφ hH hK z
  dsimp only at hq
  rw [deriv_log_power m hr hr1, deriv_deriv_log_power m hr hr1, hv, hD, smul_apply, smul_eq_mul] at hq
  exact hq.trans (log_scale_algebra m α ((m-1)/L) ⟪d,z⟫ (fderiv ℝ h y z)
    (h y) (L ^ (m-1)) r (‖z‖ ^ 2) hr)

end EndpointFN.Profile
end
