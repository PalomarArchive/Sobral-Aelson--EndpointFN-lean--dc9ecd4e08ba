module

public import EndpointFN.Frozen.LogWeight
public import EndpointFN.Frozen.Recurrence
import EndpointFN.Analysis.Critical

/-! Proof of `EndpointFN.campanato_critical`. -/

public section

open MeasureTheory Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff

namespace EndpointFN.Providers

theorem campanato_critical :
    ∀ C₀ β B : ℝ, 1 ≤ C₀ → 0 < β → 0 < B → C₀ * Real.exp (-B) < 1 → 2 * β < B →
    ∃ C : ℝ, 0 < C ∧ ∀ (R A : ℝ) (hR : 0 < R), 0 ≤ A →
      ∀ E : Ioc (0 : ℝ) R → ℝ≥0, recurrence C₀ β A β E →
      ∀ s : Ioc (0 : ℝ) R,
        (E s : ℝ) ≤ C * ((E ⟨R, hR, le_rfl⟩ : ℝ) / R ^ β + A) *
          s.val ^ β * Real.exp (B * Real.sqrt (logWeight s)) :=
  EndpointFN.Analysis.campanato_critical

end EndpointFN.Providers

end
