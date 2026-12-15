module

public import EndpointFN.Analysis.Iteration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Supercritical forcing in the Campanato iteration
The grid here is geometric in the logarithmic variable. The coefficient
in the contraction is exactly C₀ Q^(-m), also when Q = η / β.
-/

public section
open Set Filter
open scoped NNReal

namespace EndpointFN.Analysis

/-- Theorem 6.1. Each admissible base allows an exponent giving strict contraction. -/
theorem exists_log_parameters {C₀ β η : ℝ} (hC : 1 ≤ C₀) (hβ : 0 < β) (hη : β < η) :
    (∃ Q : ℝ, 1 < Q ∧ Q ≤ η / β) ∧
    ∀ Q : ℝ, 1 < Q → ∃ m : ℝ, 0 < m ∧ C₀ * Q ^ (-m) < 1 := by
  refine ⟨⟨η / β, (one_lt_div hβ).2 hη, le_rfl⟩, ?_⟩
  intro Q hQ
  have hq := Real.log_pos hQ
  have hc := zero_lt_one.trans_le hC
  have hnum := add_pos_of_nonneg_of_pos (Real.log_nonneg hC) zero_lt_one
  refine ⟨(Real.log C₀ + 1) / Real.log Q, div_pos hnum hq, ?_⟩
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hQ), mul_neg, mul_div_cancel₀ _ hq.ne']
  calc
    _ = Real.exp (Real.log C₀ + -(Real.log C₀ + 1)) := by
      rw [Real.exp_add, Real.exp_log hc]
    _ < 1 := Real.exp_lt_one_iff.mpr (by linarith only)

private theorem log_step {Q : ℝ} (hq : 0 < Q) (C₀ m : ℝ) (k : ℕ) :
    C₀ * (Q ^ k) ^ m ≤ C₀ * Q ^ (-m) * (Q ^ (k+1)) ^ m := by
  have hp := Real.rpow_pos_of_pos hq m
  rw [pow_succ, Real.mul_rpow (pow_pos hq k).le hq.le, Real.rpow_neg hq.le]
  exact le_of_eq (by field_simp)

private theorem log_force {β η Q m : ℝ} (hβ : 0 < β) (hQ : 1 < Q)
    (hQη : Q ≤ η / β) (hm : 0 < m) (k : ℕ) :
    Real.exp (η * (1 - Q ^ k) - β * (1 - Q ^ (k+1))) ≤
      Real.exp (η - β) * (Q ^ k) ^ m := by
  have hk := one_le_pow₀ hQ.le (n := k)
  have hr := mul_le_mul_of_nonneg_left ((le_div_iff₀ hβ).mp hQη) (zero_le_one.trans hk)
  apply le_trans _ (le_mul_of_one_le_right (Real.exp_pos (η - β)).le
    (Real.one_le_rpow hk hm.le))
  apply Real.exp_le_exp.mpr
  rw [pow_succ]
  linarith only [hr]

/-- Theorem 6.1. Supercritical forcing and logarithmic scales. -/
theorem campanato_log :
    ∀ C₀ β η Q m : ℝ, 1 ≤ C₀ → 0 < β → β < η → 1 < Q → Q ≤ η / β →
    0 < m → C₀ * Q ^ (-m) < 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ (R A : ℝ) (hR : 0 < R), 0 ≤ A →
      ∀ E : Ioc (0 : ℝ) R → ℝ≥0, recurrence C₀ β A η E →
      ∀ s : Ioc (0 : ℝ) R,
        (E s : ℝ) ≤ C * ((E ⟨R, hR, le_rfl⟩ : ℝ) / R ^ β + A * R ^ (η - β)) *
          s.val ^ β * logWeight s ^ m :=
  by
    intro C₀ β η Q m hC hβ _hη hQ hQη hm hμ
    have hq := zero_lt_one.trans hQ
    refine iterate_weighted (η := η) hC hβ hμ (Real.exp_pos (η - β))
      (fun k => Q ^ k) (fun t => t ^ m) (pow_zero Q)
      (fun _ _ h => pow_lt_pow_right₀ hQ h)
      (tendsto_pow_atTop_atTop_of_one_lt hQ) ?_ (Real.one_rpow m).ge
      (log_step hq C₀ m) (log_force hβ hQ hQη hm)
    exact fun _ hx _ _ h => Real.rpow_le_rpow (zero_le_one.trans hx) h hm.le

end EndpointFN.Analysis

end
