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
public import EndpointFN.Frozen.SobolevTest

@[expose] public section
noncomputable section
open MeasureTheory Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff
namespace EndpointFN

/-- Strict a.e. barriers exclude the corresponding interior contacts. -/
def lp_solution {n : ℕ} (p : ℝ) (F : Sym n → ℝ) (U : Set (Point n))
    (u f : Point n → ℝ) : Prop :=
  0 < p ∧ IsOpen U ∧
  ContinuousOn u U ∧
  ∀ V : Set (Point n), IsOpen V → V ⊆ U →
    ∀ (v : Point n → ℝ) (H : Point n → Sym n), sobolev_test p V v H →
    ∀ ε : ℝ, 0 < ε →
      ((∀ᵐ x ∂volume.restrict V, F (H x) ≤ f x - ε) →
        ∀ y ∈ V, ¬ IsLocalMaxOn (u - v) V y) ∧
      ((∀ᵐ x ∂volume.restrict V, f x + ε ≤ F (H x)) →
        ∀ y ∈ V, ¬ IsLocalMinOn (u - v) V y)
end EndpointFN
end
end
