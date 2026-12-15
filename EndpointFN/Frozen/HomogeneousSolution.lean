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
public import EndpointFN.Frozen.Sym
public import EndpointFN.Frozen.HasHessian

@[expose] public section
noncomputable section
open MeasureTheory Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff
namespace EndpointFN

/-- Upper and lower C² contacts for an increasing operator. -/
def homogeneous_solution {n : ℕ} (G : Sym n → ℝ) (U : Set (Point n))
    (h : Point n → ℝ) : Prop :=
  IsOpen U ∧
  ContinuousOn h U ∧
  ∀ x ∈ U, ∀ v : Point n → ℝ, ContDiffAt ℝ 2 v x →
    ∀ H : Sym n, has_hessian v x H →
      (IsLocalMaxOn (h - v) U x → 0 ≤ G H) ∧
      (IsLocalMinOn (h - v) U x → G H ≤ 0)
end EndpointFN
end
end
