module

public import EndpointFN.Profile.LogDerivatives
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Logarithmic factors in the radial product estimate

Both logarithmic powers have the same normalized derivative formulas with a
different weight and second derivative coefficient. The iterated logarithm
must be at least one to bound this coefficient for arbitrary real powers.
-/

public section

open Set Filter
open scoped Topology

namespace EndpointFN.Profile

private theorem weighted_derivatives {r y q m d e : ℝ} (α : ℝ)
    (hr : 0 < r) (hy : 0 ≤ y) (hq : |q| ≤ 2 + |m - 1|)
    (hd : d = -(m * y) / r) (he : e = m * y * q / r ^ 2) :
    r ^ α * |d| + r ^ (1 + α) * |e| ≤
      (1 + |m| * (3 + |m - 1|)) * r ^ (α - 1) * y := by
  rw [hd, he, abs_div, abs_div, abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg hy,
    abs_of_pos hr, abs_of_nonneg (sq_nonneg r), Real.rpow_add hr, Real.rpow_one]
  calc
    _ = (|m| * (1 + |q|)) * r ^ (α - 1) * y := by
      rw [Real.rpow_sub_one hr.ne']
      field_simp
    _ ≤ _ := by
      have h : 1 + |q| ≤ 3 + |m - 1| := by linarith only [hq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left h (abs_nonneg m)).trans
          (le_add_of_nonneg_left zero_le_one)) (Real.rpow_nonneg hr.le _)) hy

private theorem log_coefficient {b : ℝ} (m : ℝ) (hb : 1 ≤ b) :
    |1 + (m - 1) / b| ≤ 2 + |m - 1| := by
  apply (abs_add_le _ _).trans
  rw [abs_one, abs_div, abs_of_pos (zero_lt_one.trans_le hb)]
  exact add_le_add (by norm_num) (div_le_self (abs_nonneg _) hb)

private theorem iterated_coefficient {b t : ℝ} (m : ℝ) (hb : 1 ≤ b) (ht : 1 ≤ t) :
    |1 - 1 / b + (m - 1) / (b * t)| ≤ 2 + |m - 1| := by
  apply (abs_add_le _ _).trans
  apply add_le_add
  · apply (abs_sub _ _).trans
    rw [abs_div, abs_one, abs_of_pos (zero_lt_one.trans_le hb)]
    exact (add_le_add le_rfl (div_le_self zero_le_one hb)).trans_eq (by norm_num)
  · have h := one_le_mul_of_one_le_of_one_le hb ht
    rw [abs_div, abs_of_pos (zero_lt_one.trans_le h)]
    exact div_le_self (abs_nonneg _) h

/-- A common small radius suffices for both derivative bounds, including negative powers. -/
theorem log_derivative_bounds (α m : ℝ) :
    ∃ D δ : ℝ, 0 < D ∧ 0 < δ ∧ ∀ r : ℝ, 0 < r → r < 1 → r < δ →
      let b := 1 + Real.log (1 / r)
      let φ := fun x : ℝ => (1 + Real.log (1 / x)) ^ m
      let ψ := fun x : ℝ => Real.log (1 + Real.log (1 / x)) ^ m
      r ^ α * |deriv φ r| + r ^ (1 + α) * |deriv (deriv φ) r| ≤
        D * r ^ (α - 1) * b ^ (m - 1) ∧
      r ^ α * |deriv ψ r| + r ^ (1 + α) * |deriv (deriv ψ) r| ≤
        D * r ^ (α - 1) * Real.log b ^ (m - 1) / b := by
  obtain ⟨δ,hδ,hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (tendsto_iterated_log.eventually (eventually_ge_atTop 1))
  refine ⟨1 + |m| * (3 + |m - 1|),δ,by positivity,hδ,?_⟩
  intro r hr hr1 hrδ b φ ψ
  have hb : 1 < b := one_lt_radial_log hr hr1
  have hb0 := zero_lt_one.trans hb
  have ht : 1 ≤ Real.log b := hd (show r ∈ Ioo 0 δ from ⟨hr,hrδ⟩)
  constructor
  · exact weighted_derivatives α hr (Real.rpow_nonneg hb0.le _) (log_coefficient m hb.le)
      (deriv_log_power m hr hr1) (deriv_deriv_log_power m hr hr1)
  · rw [mul_div_assoc]
    refine weighted_derivatives α hr
      (div_nonneg (Real.rpow_nonneg (zero_le_one.trans ht) _) hb0.le)
      (iterated_coefficient m hb.le ht) ?_ ?_
    · rw [show deriv ψ r = -(m * Real.log b ^ (m - 1)) / (r * b) from
        deriv_iterated_log_power m hr hr1]
      field_simp
    · rw [show deriv (deriv ψ) r =
        m * Real.log b ^ (m - 1) * (1 - 1 / b + (m - 1) / (b * Real.log b)) /
        (r ^ 2 * b) from deriv_deriv_iterated_log_power m hr hr1]
      field_simp

end EndpointFN.Profile
end
