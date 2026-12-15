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
public import EndpointFN.Frozen.LocalLp
public import EndpointFN.Frozen.WeakPartial

@[expose] public section
noncomputable section
open MeasureTheory Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff
namespace EndpointFN

/-- A continuous representative of a local Sobolev test with weak Hessian H. -/
def sobolev_test {n : ℕ} (p : ℝ) (U : Set (Point n))
    (v : Point n → ℝ) (H : Point n → Sym n) : Prop :=
  0 < p ∧ IsOpen U ∧
  ContinuousOn v U ∧ local_lp p U v ∧
  ∃ d : Fin n → Point n → ℝ, ∀ i,
    local_lp p U (d i) ∧ weak_partial U v (d i) i ∧
    ∀ j, local_lp p U (fun x => (H x).val i j) ∧
      weak_partial U (d i) (fun x => (H x).val i j) j
end EndpointFN
end
end
