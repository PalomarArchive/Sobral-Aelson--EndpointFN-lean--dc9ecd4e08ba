module

public import EndpointFN.Frozen.ClassicalSource
public import EndpointFN.Profile.LogBounds
import EndpointFN.Foundation.Hessian
import Mathlib.Tactic.FieldSimp

/-!
# Separate derivative bounds and source uniqueness in Proposition 7.1

Taking exponent zero in the scalar weighted bounds fixes the constants before
the profile exponent is chosen. Hessian uniqueness fixes the sources on the
punctured ball and leaves their values outside that set arbitrary.
-/

public section

open Set Metric

namespace EndpointFN.Profile

/-- The two derivative bounds of Proposition 7.1,
with common constants depending only on the real power. -/
theorem logarithmic_derivative_estimates (m : ℝ) :
    let b := fun r : ℝ => 1 + Real.log (1 / r)
    let φ := fun r : ℝ => b r ^ m
    let ψ := fun r : ℝ => Real.log (b r) ^ m
    (∀ r ∈ Ioo (0 : ℝ) 1, 0 < φ r ∧ 0 < ψ r) ∧
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ r : ℝ, 0 < r → r < 1 → r < δ →
      |deriv φ r| ≤ C * b r ^ (m - 1) / r ∧
      |deriv (deriv φ) r| ≤ C * b r ^ (m - 1) / r ^ 2 ∧
      |deriv ψ r| ≤ C * Real.log (b r) ^ (m - 1) / (r * b r) ∧
      |deriv (deriv ψ) r| ≤ C * Real.log (b r) ^ (m - 1) / (r ^ 2 * b r) := by
  intro b φ ψ
  obtain ⟨C,δ,hC,hδ,hD⟩ := log_derivative_bounds 0 m
  refine ⟨?_,C,δ,hC,hδ,?_⟩
  · intro r hr
    have h := one_lt_radial_log hr.1 hr.2
    exact ⟨Real.rpow_pos_of_pos (zero_lt_one.trans h) m,
      Real.rpow_pos_of_pos (Real.log_pos h) m⟩
  intro r hr hr1 hrδ
  have hb : 0 < b r := zero_lt_one.trans (one_lt_radial_log hr hr1)
  obtain ⟨hφ,hψ⟩ := hD r hr hr1 hrδ
  simp only [Real.rpow_zero, add_zero, zero_sub, Real.rpow_one, Real.rpow_neg_one, one_mul] at hφ hψ
  change |deriv φ r| + r * |deriv (deriv φ) r| ≤ C * r⁻¹ * b r ^ (m - 1) at hφ
  change |deriv ψ r| + r * |deriv (deriv ψ) r| ≤ C * r⁻¹ * Real.log (b r) ^ (m - 1) / b r at hψ
  refine ⟨?_,?_,?_,?_⟩
  · refine (le_add_of_nonneg_right (mul_nonneg hr.le (abs_nonneg _))).trans (hφ.trans_eq ?_)
    ring
  · refine le_of_mul_le_mul_left ?_ hr
    refine (le_add_of_nonneg_left (abs_nonneg _)).trans (hφ.trans_eq ?_)
    field_simp
  · refine (le_add_of_nonneg_right (mul_nonneg hr.le (abs_nonneg _))).trans (hψ.trans_eq ?_)
    rw [div_mul_eq_div_div]
    ring
  · refine le_of_mul_le_mul_left ?_ hr
    refine (le_add_of_nonneg_left (abs_nonneg _)).trans (hψ.trans_eq ?_)
    field_simp

/-- For any classical solution the admissible source functions are exactly
the ambient representatives agreeing on the open equation domain. -/
theorem classical_source_iff_eqOn {n : ℕ} {F : Sym n → ℝ} {U : Set (Point n)}
    {v g k : Point n → ℝ} (hg : classical_source F U v g) :
    classical_source F U v k ↔ EqOn k g U := by
  constructor
  · intro hk x hx
    obtain ⟨A,hA,ha⟩ := hg.2 x hx
    obtain ⟨B,hB,hb⟩ := hk.2 x hx
    rw [ha,hb,Foundation.has_hessian_unique hA hB]
  · intro he
    refine ⟨hg.1,fun x hx => ?_⟩
    obtain ⟨A,hA,ha⟩ := hg.2 x hx
    exact ⟨A,hA,(he hx).trans ha⟩

end EndpointFN.Profile
end
