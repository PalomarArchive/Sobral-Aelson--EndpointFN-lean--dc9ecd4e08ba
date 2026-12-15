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

@[expose] public section
noncomputable section
open MeasureTheory Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff
namespace EndpointFN

/-- Equation (6.1). A two-scale recurrence, without regularity of E. -/
def recurrence {R : ℝ} (C₀ β A η : ℝ) (E : Ioc (0 : ℝ) R → ℝ≥0) : Prop :=
  ∀ s r : Ioc (0 : ℝ) R, s.val < r.val →
    (E s : ℝ) ≤ C₀ * (s.val / r.val) ^ β * (E r : ℝ) + A * r.val ^ η
end EndpointFN
end
end
