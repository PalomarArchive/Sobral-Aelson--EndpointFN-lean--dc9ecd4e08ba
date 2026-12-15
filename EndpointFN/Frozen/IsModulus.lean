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

/-- Definition 4.3. Restrict a real function to [0,D], allowing infinite diameter. -/
def is_modulus (D : ℝ≥0∞) (w : ℝ → ℝ) : Prop :=
  let I := {r : ℝ | 0 ≤ r ∧ ENNReal.ofReal r ≤ D}
  ContinuousOn w I ∧ MonotoneOn w I ∧ w 0 = 0 ∧
    (∀ r ∈ I, 0 ≤ w r) ∧ ∀ r ∈ I, 0 < r → 0 < w r
end EndpointFN
end
end
