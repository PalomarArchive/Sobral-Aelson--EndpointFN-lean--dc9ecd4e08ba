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

/-- Distributional identity for the i-th partial derivative of locally integrable functions. -/
def weak_partial {n : ℕ} (U : Set (Point n)) (v w : Point n → ℝ) (i : Fin n) : Prop :=
  IsOpen U ∧
  LocallyIntegrableOn v U volume ∧ LocallyIntegrableOn w U volume ∧
  ∀ ψ : Point n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
    (∫ x in U, v x * fderiv ℝ ψ x (EuclideanSpace.single i 1)) =
      -(∫ x in U, w x * ψ x)
end EndpointFN
end
end
