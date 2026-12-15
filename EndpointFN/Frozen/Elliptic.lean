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
public import EndpointFN.Frozen.Sym
public import EndpointFN.Frozen.Pucci

@[expose] public section
noncomputable section
open MeasureTheory Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff
namespace EndpointFN

/-- Definition 2.1, including continuity. Parameter order is lower, upper. -/
def elliptic {n : ℕ} (l L : ℝ) (G : Sym n → ℝ) : Prop :=
  Continuous G ∧ ∀ X Y : Sym n,
    pucci l L (X - Y) ≤ G X - G Y ∧ G X - G Y ≤ pucci L l (X - Y)
end EndpointFN
end
end
