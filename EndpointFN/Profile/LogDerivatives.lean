module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Exact radial derivatives for the two logarithmic profiles

On the entire open interval of radii, both bases are strictly positive. The
factored second derivatives keep the terms needed for the signed estimate
on a cone as well as the absolute upper estimates in Proposition 7.1.
-/

public section

open Filter Set
open scoped Topology

namespace EndpointFN.Profile

variable {r : ℝ}

theorem one_lt_radial_log (hr : 0 < r) (hr1 : r < 1) :
    1 < 1 + Real.log (1 / r) :=
  lt_add_of_pos_right _ (Real.log_pos ((one_lt_div hr).mpr hr1))

theorem tendsto_radial_log :
    Tendsto (fun r : ℝ => 1 + Real.log (1 / r)) (𝓝[>] 0) atTop := by
  simp only [one_div]
  exact tendsto_const_nhds.add_atTop (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero)

theorem tendsto_iterated_log :
    Tendsto (fun r : ℝ => Real.log (1 + Real.log (1 / r))) (𝓝[>] 0) atTop :=
  Real.tendsto_log_atTop.comp tendsto_radial_log

private theorem smooth_log :
    ContDiffOn ℝ 2 (fun r : ℝ => 1 + Real.log (1 / r)) (Ioo (0 : ℝ) 1) := by
  simp only [one_div, Real.log_inv, ← sub_eq_add_neg]
  exact contDiffOn_const.sub (contDiffOn_id.log fun _ hr => hr.1.ne')

theorem contDiffOn_log_power (m : ℝ) :
    ContDiffOn ℝ 2 (fun r : ℝ => (1 + Real.log (1 / r)) ^ m) (Ioo (0 : ℝ) 1) :=
  smooth_log.rpow_const_of_ne fun _ hr => (zero_lt_one.trans (one_lt_radial_log hr.1 hr.2)).ne'

theorem contDiffOn_iterated_log_power (m : ℝ) :
    ContDiffOn ℝ 2 (fun r : ℝ => Real.log (1 + Real.log (1 / r)) ^ m) (Ioo (0 : ℝ) 1) :=
  (smooth_log.log fun _ hr => (zero_lt_one.trans (one_lt_radial_log hr.1 hr.2)).ne').rpow_const_of_ne
    fun _ hr => (Real.log_pos (one_lt_radial_log hr.1 hr.2)).ne'

private theorem radial_deriv (hr : 0 < r) :
    HasDerivAt (fun x : ℝ => 1 + Real.log (1 / x)) (-r⁻¹) r := by
  simp only [one_div, Real.log_inv, ← sub_eq_add_neg]
  exact (Real.hasDerivAt_log hr.ne').const_sub 1

theorem deriv_log_power (m : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    deriv (fun x : ℝ => (1 + Real.log (1 / x)) ^ m) r =
      -(m * (1 + Real.log (1 / r)) ^ (m - 1)) / r := by
  have hb := zero_lt_one.trans (one_lt_radial_log hr hr1)
  rw [((radial_deriv hr).rpow_const (p := m) (Or.inl hb.ne')).deriv]
  ring

theorem deriv_deriv_log_power (m : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    deriv (deriv (fun x : ℝ => (1 + Real.log (1 / x)) ^ m)) r =
      m * (1 + Real.log (1 / r)) ^ (m - 1) *
        (1 + (m - 1) / (1 + Real.log (1 / r))) / r ^ 2 := by
  have hb := zero_lt_one.trans (one_lt_radial_log hr hr1)
  have he : deriv (fun x : ℝ => (1 + Real.log (1 / x)) ^ m) =ᶠ[𝓝 r]
      fun x => -(m * (1 + Real.log (1 / x)) ^ (m - 1)) / x := by
    filter_upwards [Ioo_mem_nhds hr hr1] with x hx
    exact deriv_log_power m hx.1 hx.2
  have hd := (radial_deriv hr).rpow_const (p := m - 1) (Or.inl hb.ne')
  refine he.deriv_eq.trans (((hd.const_mul m).neg.div (hasDerivAt_id r) hr.ne').deriv.trans ?_)
  simp only [Pi.neg_apply, id_eq, Real.rpow_sub_one hb.ne' (m - 1)]
  field_simp
  ring

theorem deriv_iterated_log_power (m : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    deriv (fun x : ℝ => Real.log (1 + Real.log (1 / x)) ^ m) r =
      -(m * Real.log (1 + Real.log (1 / r)) ^ (m - 1)) / (r * (1 + Real.log (1 / r))) := by
  have hb := one_lt_radial_log hr hr1
  have hd := (radial_deriv hr).log (zero_lt_one.trans hb).ne'
  rw [(hd.rpow_const (p := m) (Or.inl (Real.log_pos hb).ne')).deriv, ← div_div]
  ring

theorem deriv_deriv_iterated_log_power (m : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    let b := 1 + Real.log (1 / r)
    let t := Real.log b
    deriv (deriv (fun x : ℝ => Real.log (1 + Real.log (1 / x)) ^ m)) r =
      m * t ^ (m - 1) * (1 - 1 / b + (m - 1) / (b * t)) / (r ^ 2 * b) := by
  intro b t
  have hb : 0 < b := zero_lt_one.trans (one_lt_radial_log hr hr1)
  have ht : 0 < t := Real.log_pos (one_lt_radial_log hr hr1)
  have he : deriv (fun x : ℝ => Real.log (1 + Real.log (1 / x)) ^ m) =ᶠ[𝓝 r]
      fun x => -(m * Real.log (1 + Real.log (1 / x)) ^ (m - 1)) / (x * (1 + Real.log (1 / x))) := by
    filter_upwards [Ioo_mem_nhds hr hr1] with x hx
    exact deriv_iterated_log_power m hx.1 hx.2
  have hd := ((radial_deriv hr).log hb.ne').rpow_const (p := m - 1) (Or.inl ht.ne')
  have hden := (hasDerivAt_id r).mul (radial_deriv hr)
  refine he.deriv_eq.trans (((hd.const_mul m).neg.div hden (mul_pos hr hb).ne').deriv.trans ?_)
  change (-(m * (-r⁻¹ / b * (m - 1) * t ^ (m - 1 - 1))) * (r * b) -
    -(m * t ^ (m - 1)) * (1 * b + r * -r⁻¹)) / (r * b) ^ 2 = _
  rw [Real.rpow_sub_one ht.ne' (m - 1)]
  field_simp
  ring

end EndpointFN.Profile
end
