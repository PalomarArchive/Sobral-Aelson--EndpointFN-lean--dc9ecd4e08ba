module

public import EndpointFN.Frozen.LogWeight
public import EndpointFN.Frozen.Recurrence
import EndpointFN.Analysis.CriticalScales
import EndpointFN.Analysis.Iteration

/-!
# The critical Campanato estimate

Specialize the weighted iteration to the square scales of Theorem 6.2.
-/

public section

open Set
open scoped NNReal

namespace EndpointFN.Analysis

/-- Theorem 6.2. Critical forcing and square-logarithmic scales. -/
theorem campanato_critical :
    ∀ C₀ β B : ℝ, 1 ≤ C₀ → 0 < β → 0 < B → C₀ * Real.exp (-B) < 1 → 2 * β < B →
    ∃ C : ℝ, 0 < C ∧ ∀ (R A : ℝ) (hR : 0 < R), 0 ≤ A →
      ∀ E : Ioc (0 : ℝ) R → ℝ≥0, recurrence C₀ β A β E →
      ∀ s : Ioc (0 : ℝ) R,
        (E s : ℝ) ≤ C * ((E ⟨R, hR, le_rfl⟩ : ℝ) / R ^ β + A) *
          s.val ^ β * Real.exp (B * Real.sqrt (logWeight s)) := by
  intro C₀ β B hC hβ hB hμ hgap
  have hW₁ := Real.one_le_exp_iff.2 (mul_nonneg hB.le (Real.sqrt_nonneg 1))
  simpa only [sub_self, Real.rpow_zero, mul_one] using
    iterate_weighted (η := β) hC hβ hμ (Real.exp_pos β)
      criticalScale (fun t => Real.exp (B * Real.sqrt t))
      criticalScale_zero strictMono_criticalScale tendsto_criticalScale
      ((monotone_critical_weight hB.le).monotoneOn _) hW₁
      (fun k => (critical_weight_step C₀ B k).le) (critical_forcing_le hgap.le)

end EndpointFN.Analysis

end
