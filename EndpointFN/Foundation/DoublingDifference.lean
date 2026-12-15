module

public import EndpointFN.Frozen.Point
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Recovering sublinear first differences by doubling the step

If the desired first-difference bound fails, the second-difference inequality
forces failure at twice the step. Once the scale reaches the given threshold,
the bound follows from the uniform size of the function.
-/

public section

namespace EndpointFN.Foundation

theorem first_difference_of_second_difference {β ρ K : ℝ}
    (hβ : 0 < β) (hβ' : β < 1) (hρ : 0 < ρ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (n : ℕ) (u : Point n → ℝ) (x : Point n) (M : ℝ), 0 ≤ M →
      (∀ v, ‖v‖ < 2 * ρ → |u (x+v) - u x| ≤ 2*M) →
      (∀ v, 0 < ‖v‖ → ‖v‖ < ρ →
        |(u (x+v+v) - u (x+v)) - (u (x+v) - u x)| ≤ K * M * ‖v‖^β) →
      ∀ v, 0 < ‖v‖ → ‖v‖ < ρ → |u (x+v) - u x| ≤ D * M * ‖v‖^β := by
  have h2 : (2 : ℝ)^β < 2 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hβ'
  let D := max (2 / ρ ^ β) (K / (2 - 2 ^ β))
  have hD : 0 ≤ D := le_trans (by positivity) (le_max_left _ _)
  have hD₁ : 2 ≤ D * ρ^β := (div_le_iff₀ (by positivity : 0 < ρ^β)).mp (le_max_left _ _)
  have hD₂ : K ≤ D * (2 - 2 ^ β) := (div_le_iff₀ (sub_pos.mpr h2)).mp (le_max_right _ _)
  refine ⟨D, hD, ?_⟩
  intro n u x M hM hb hs
  have haux (m : ℕ) : ∀ v : Point n, 0 < ‖v‖ → ‖v‖ < 2*ρ →
      ρ ≤ 2^m * ‖v‖ → |u (x+v) - u x| ≤ D * M * ‖v‖^β := by
    induction m with
    | zero =>
      intro v hv hv' hge
      have hρv : ρ ≤ ‖v‖ := by simpa using hge
      refine (hb v hv').trans ?_
      rw [mul_right_comm D M]
      exact mul_le_mul_of_nonneg_right (hD₁.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hρ.le hρv hβ.le) hD)) hM
    | succ m ih =>
      intro v hv hv' hge
      rcases le_or_gt ρ ‖v‖ with hρv | hρv
      · refine (hb v hv').trans ?_
        rw [mul_right_comm D M]
        exact mul_le_mul_of_nonneg_right (hD₁.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hρ.le hρv hβ.le) hD)) hM
      have hnorm : ‖v+v‖ = 2*‖v‖ := by
        rw [← two_smul ℝ v, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      have h := ih (v+v) (by rw [hnorm]; positivity) (by rw [hnorm]; linarith)
        (by rwa [hnorm, ← mul_assoc, ← pow_succ])
      rw [← add_assoc, hnorm, Real.mul_rpow (by norm_num) hv.le] at h
      have hcost := mul_le_mul_of_nonneg_right hD₂
        (by positivity : 0 ≤ M * ‖v‖^β)
      obtain ⟨h₁,h₂⟩ := abs_le.mp h
      obtain ⟨h₃,h₄⟩ := abs_le.mp (hs v hv hρv)
      apply abs_le.mpr
      constructor <;> linarith only [h₁,h₂,h₃,h₄,hcost]
  intro v hv hv'
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (ρ / ‖v‖) (by norm_num : (1 : ℝ) < 2)
  exact haux m v hv (by linarith) ((div_lt_iff₀ hv).mp hm).le

end EndpointFN.Foundation
end
