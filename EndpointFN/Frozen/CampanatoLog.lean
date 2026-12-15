module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Order.LocalExtr
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.EMetricSpace.Diam
public import EndpointFN.Frozen.LogWeight
public import EndpointFN.Frozen.Recurrence
import EndpointFN.Providers.CampanatoLog

@[expose] public section
noncomputable section
open MeasureTheory Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff
namespace EndpointFN

/-- Theorem 6.1. Supercritical forcing and logarithmic scales. -/
theorem campanato_log :
    ∀ C₀ β η Q m : ℝ, 1 ≤ C₀ → 0 < β → β < η → 1 < Q → Q ≤ η / β →
    0 < m → C₀ * Q ^ (-m) < 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ (R A : ℝ) (hR : 0 < R), 0 ≤ A →
      ∀ E : Ioc (0 : ℝ) R → ℝ≥0, recurrence C₀ β A η E →
      ∀ s : Ioc (0 : ℝ) R,
        (E s : ℝ) ≤ C * ((E ⟨R, hR, le_rfl⟩ : ℝ) / R ^ β + A * R ^ (η - β)) *
          s.val ^ β * logWeight s ^ m :=
  by exact EndpointFN.Providers.campanato_log
end EndpointFN
end
end
