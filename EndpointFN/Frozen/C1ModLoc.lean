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
public import EndpointFN.Frozen.IsModulus
public import EndpointFN.Frozen.ModulusSeminorm

@[expose] public section
noncomputable section
open MeasureTheory Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff
namespace EndpointFN

/-- Definition 4.3. Local C¹ regularity with the specified gradient modulus. -/
def c1_mod_loc {n : ℕ} (U : Set (Point n)) (u : Point n → ℝ)
    {w : ℝ → ℝ} (hw : is_modulus (ediam U) w) : Prop :=
  (∀ x ∈ U, DifferentiableAt ℝ u x) ∧
  ∀ K : Set (Point n), ∀ hK : inside K U,
    modulusSeminorm K (gradient u) hw (ediam_mono (subset_closure.trans hK.2)) < ⊤
end EndpointFN
end
end
