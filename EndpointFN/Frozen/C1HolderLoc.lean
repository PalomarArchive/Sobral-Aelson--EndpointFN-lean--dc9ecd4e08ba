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
public import EndpointFN.Frozen.Inside

@[expose] public section
noncomputable section
open MeasureTheory Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff
namespace EndpointFN

/-- Theorem 2.2. Local differentiability with a compact-wise Hölder gradient. -/
def c1_holder_loc {n : ℕ} (U : Set (Point n)) (u : Point n → ℝ) (a : ℝ) : Prop :=
  (∀ x ∈ U, DifferentiableAt ℝ u x) ∧
  ∀ K : Set (Point n), inside K U → ∃ M : ℝ, 0 ≤ M ∧
    ∀ x ∈ K, ∀ z ∈ K, ‖gradient u x - gradient u z‖ ≤ M * dist x z ^ a
end EndpointFN
end
end
