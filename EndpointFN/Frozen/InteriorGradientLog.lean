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
public import EndpointFN.Frozen.Inside
public import EndpointFN.Frozen.C1HolderLoc
public import EndpointFN.Frozen.InteriorRadius
public import EndpointFN.Frozen.HomogeneousSolution
public import EndpointFN.Frozen.LpSolution
import EndpointFN.Providers.InteriorGradientLog

@[expose] public section
noncomputable section
open MeasureTheory Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff
namespace EndpointFN

/-- Corollary 4.5. Uniform interior gradient estimate with the homogeneous pair. -/
theorem interior_gradient_log :
    ∀ (n : ℕ) (l L : ℝ), 2 ≤ n → 0 < l → l ≤ L →
    ∃ α H : ℝ, 0 < α ∧ α < 1 ∧ 1 ≤ H ∧
      (∀ G : Sym n → ℝ, in_family l L G →
       ∀ h : Point n → ℝ, (∃ M : ℝ, ∀ x ∈ ball (0 : Point n) 1, |h x| ≤ M) →
         homogeneous_solution G (ball 0 1) h →
         c1_holder_loc (ball 0 1) h α ∧
         ∀ r : ℝ, 0 < r → r < 1 →
           excess (ball 0 r) h ≤ ENNReal.ofReal (H * r ^ (1 + α)) *
             eLpNorm h ⊤ (volume.restrict (ball 0 1))) ∧
      (∀ p : ℝ, (n : ℝ) < p → α < 1 - (n : ℝ) / p →
       ∀ Q m : ℝ, 1 < Q → Q ≤ (2 - (n : ℝ) / p) / (1 + α) →
         0 < m → H * Q ^ (-m) < 1 →
       ∃ C : ℝ → ℝ, (∀ t : ℝ, 0 < t → 0 < C t) ∧
         ∀ F : Sym n → ℝ, in_family l L F →
         ∀ U : Set (Point n), IsOpen U → ∀ u f : Point n → ℝ,
           MemLp f (ENNReal.ofReal p) (volume.restrict U) → lp_solution p F U u f →
           (∀ y ∈ U, DifferentiableAt ℝ u y) ∧
           ∀ K : Set (Point n), inside K U →
             let ρ := interiorRadius K U
             let D := Metric.diam K + 2 * ρ
             ∀ x ∈ K, ∀ z ∈ K, x ≠ z →
               let d := dist x z
               edist (gradient u x) (gradient u z) ≤
                 ENNReal.ofReal (C ρ⁻¹ * d ^ α * (1 + Real.log (D / d)) ^ m) *
                   (eLpNorm u ⊤ (volume.restrict U) +
                     eLpNorm f (ENNReal.ofReal p) (volume.restrict U))) :=
  by exact EndpointFN.Providers.interior_gradient_log
end EndpointFN
end
end
