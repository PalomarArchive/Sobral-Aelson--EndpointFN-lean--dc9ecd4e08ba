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
public import EndpointFN.Frozen.IsModulus

@[expose] public section
noncomputable section
open MeasureTheory Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff
namespace EndpointFN

/-- Definition 4.3. The extended seminorm with the full set of distinct pairs. -/
def modulusSeminorm {n : ℕ} (K : Set (Point n)) (v : Point n → Point n)
    {D : ℝ≥0∞} {w : ℝ → ℝ} (_hw : is_modulus D w) (_hK : ediam K ≤ D) : ℝ≥0∞ :=
  ⨆ x ∈ K, ⨆ z ∈ K, ⨆ (_ : x ≠ z),
    edist (v x) (v z) / ENNReal.ofReal (w (dist x z))
end EndpointFN
end
end
