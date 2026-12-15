module

public import EndpointFN.Frozen.LogWeight
public import EndpointFN.Frozen.Recurrence
import EndpointFN.Analysis.Logarithmic

/-! Proof of `EndpointFN.campanato_log`. -/

public section

open MeasureTheory Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff

namespace EndpointFN.Providers

theorem campanato_log :
    ∀ C₀ β η Q m : ℝ, 1 ≤ C₀ → 0 < β → β < η → 1 < Q → Q ≤ η / β →
    0 < m → C₀ * Q ^ (-m) < 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ (R A : ℝ) (hR : 0 < R), 0 ≤ A →
      ∀ E : Ioc (0 : ℝ) R → ℝ≥0, recurrence C₀ β A η E →
      ∀ s : Ioc (0 : ℝ) R,
        (E s : ℝ) ≤ C * ((E ⟨R, hR, le_rfl⟩ : ℝ) / R ^ β + A * R ^ (η - β)) *
          s.val ^ β * logWeight s ^ m :=
  EndpointFN.Analysis.campanato_log

end EndpointFN.Providers

end
