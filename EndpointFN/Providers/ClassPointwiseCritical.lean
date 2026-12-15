module

public import EndpointFN.Frozen.Point
public import EndpointFN.Frozen.Sym
public import EndpointFN.Frozen.InFamily
public import EndpointFN.Frozen.Excess
public import EndpointFN.Frozen.AffineError
public import EndpointFN.Frozen.HomogeneousSolution
public import EndpointFN.Frozen.LpSolution
import EndpointFN.Endpoint.Subclass

/-! Proof of `EndpointFN.class_pointwise_critical`. -/

public section

open MeasureTheory Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff

namespace EndpointFN.Providers

theorem class_pointwise_critical :
    ∀ (n : ℕ) (l L : ℝ), 2 ≤ n → 0 < l → l ≤ L →
    ∀ α H : ℝ, 0 < α → α < 1 → 1 ≤ H →
    ∀ p : ℝ, (n : ℝ) < p → α = 1 - (n : ℝ) / p →
    ∀ A : ℝ, 0 < A → H * Real.exp (-A) < 1 → 2 * (1 + α) < A →
    ∃ C : ℝ, 0 < C ∧
      ∀ S : Set (Sym n → ℝ), (∀ G ∈ S, in_family l L G) →
        (∀ G ∈ S, ∀ h : Point n → ℝ,
          (∃ M : ℝ, ∀ x ∈ ball (0 : Point n) 1, |h x| ≤ M) →
          homogeneous_solution G (ball 0 1) h →
          ∀ r : ℝ, 0 < r → r < 1 →
            excess (ball 0 r) h ≤ ENNReal.ofReal (H * r ^ (1 + α)) *
              eLpNorm h ⊤ (volume.restrict (ball 0 1))) →
        ∀ F ∈ S,
        ∀ (x₀ : Point n) (R : ℝ), 0 < R → ∀ u f : Point n → ℝ,
          ContinuousOn u (closedBall x₀ R) →
          MemLp f (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) →
          lp_solution p F (ball x₀ R) u f →
          ∃ b : Point n, HasGradientAt u b x₀ ∧
            affineError u x₀ b x₀ = 0 ∧
            ∀ x ∈ ball x₀ R, x ≠ x₀ →
              let d := dist x x₀
              let θ := excess (ball x₀ R) u / ENNReal.ofReal (R ^ (1 + α)) +
                eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball x₀ R))
              ENNReal.ofReal (affineError u x₀ b x) ≤
                ENNReal.ofReal (C * d ^ (1 + α) * Real.exp (A * Real.sqrt (1 + Real.log (R / d)))) * θ :=
  EndpointFN.Endpoint.class_pointwise_critical

end EndpointFN.Providers

end
