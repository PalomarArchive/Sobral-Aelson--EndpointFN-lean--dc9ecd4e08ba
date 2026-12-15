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
public import EndpointFN.Frozen.InFamily
public import EndpointFN.Frozen.Excess
public import EndpointFN.Frozen.C1HolderLoc
public import EndpointFN.Frozen.HomogeneousSolution
import EndpointFN.Providers.HomogeneousEstimate

@[expose] public section
noncomputable section
open MeasureTheory Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff
namespace EndpointFN

/-- Theorem 2.2. One uniform pair for local regularity and affine approximation. -/
theorem homogeneous_estimate :
    ∀ (n : ℕ) (l L : ℝ), 2 ≤ n → 0 < l → l ≤ L →
    ∃ α H : ℝ, 0 < α ∧ α < 1 ∧ 1 ≤ H ∧
      ∀ G : Sym n → ℝ, in_family l L G →
      ∀ h : Point n → ℝ, (∃ M : ℝ, ∀ x ∈ ball (0 : Point n) 1, |h x| ≤ M) →
        homogeneous_solution G (ball 0 1) h →
        c1_holder_loc (ball 0 1) h α ∧
        ∀ r : ℝ, 0 < r → r < 1 →
          excess (ball 0 r) h ≤ ENNReal.ofReal (H * r ^ (1 + α)) *
            eLpNorm h ⊤ (volume.restrict (ball 0 1)) :=
  by exact EndpointFN.Providers.homogeneous_estimate
end EndpointFN
end
end
