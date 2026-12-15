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
public import EndpointFN.Frozen.C1ModLoc
public import EndpointFN.Frozen.ExpandsAt
import EndpointFN.Providers.GradientOfExpansions

@[expose] public section
noncomputable section
open MeasureTheory Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff
namespace EndpointFN

/-- Lemma 4.4. The same slopes give differentiability and both bounds, with a local consequence. -/
theorem gradient_of_expansions :
    ∀ n : ℕ, 2 ≤ n → ∃ C : ℝ, 0 < C ∧
    ∀ U : Set (Point n), IsOpen U → ∀ (w : ℝ → ℝ) (hw : is_modulus (ediam U) w),
    ∀ u : Point n → ℝ, MemLp u ⊤ (volume.restrict U) →
      (∀ (K : Set (Point n)) (hK : inside K U) (R : ℝ), 0 < R →
        (∀ y ∈ K, ball y R ⊆ U) →
        ∀ M : ℝ, 0 ≤ M → ∀ b : Point n → Point n,
          (∀ y ∈ K, expands_at u w R M y (b y)) →
          (∀ y ∈ K, HasGradientAt u (b y) y) ∧
          (∀ x ∈ K, ∀ z ∈ K, 0 < dist x z → dist x z < R / 4 →
            ‖gradient u x - gradient u z‖ ≤ C * M * w (dist x z)) ∧
          ContinuousOn (gradient u) K ∧
          (let N := modulusSeminorm K (gradient u) hw (ediam_mono (subset_closure.trans hK.2))
           N < ⊤ ∧ (K = ∅ → N = 0) ∧ (K.Nonempty →
             N ≤ ENNReal.ofReal (C * M) + ENNReal.ofReal (C / w (R / 4)) *
               (eLpNorm u ⊤ (volume.restrict U) / ENNReal.ofReal R +
                 ENNReal.ofReal (M * w R))))) ∧
      ((∀ K : Set (Point n), inside K U →
          ∃ R M : ℝ, 0 < R ∧ 0 ≤ M ∧
            (∀ y ∈ K, ball y R ⊆ U) ∧
            ∀ y ∈ K, ∃ b : Point n, expands_at u w R M y b) →
        c1_mod_loc U u hw) :=
  by exact EndpointFN.Providers.gradient_of_expansions
end EndpointFN
end
end
