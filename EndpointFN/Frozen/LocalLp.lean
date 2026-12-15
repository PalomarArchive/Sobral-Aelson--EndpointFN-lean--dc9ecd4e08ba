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
public import EndpointFN.Frozen.Point

@[expose] public section
noncomputable section
open MeasureTheory Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff
namespace EndpointFN

/-- Local Lᵖ membership on an open set, using the unnormalized restricted measure. -/
def local_lp {n : ℕ} (p : ℝ) (U : Set (Point n)) (v : Point n → ℝ) : Prop :=
  0 < p ∧ IsOpen U ∧
  ∀ K : Set (Point n), IsCompact K → K ⊆ U →
    MemLp v (ENNReal.ofReal p) (volume.restrict K)
end EndpointFN
end
end
