module

public import EndpointFN.Endpoint.FixedScale
public import EndpointFN.Endpoint.Localized
public import EndpointFN.Frozen.C1HolderLoc
import EndpointFN.Foundation.HomogeneousBound

/-! # One homogeneous pair for all six clauses -/

public section
open Set Metric MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace EndpointFN.Endpoint

theorem endpoint_family :
    ∀ (n : ℕ) (l L : ℝ), 2 ≤ n → 0 < l → l ≤ L →
    ∃ α H : ℝ, 0 < α ∧ α < 1 ∧ 1 ≤ H ∧
      (∀ G : Sym n → ℝ, in_family l L G →
       ∀ h : Point n → ℝ, (∃ M : ℝ, ∀ x ∈ ball (0 : Point n) 1, |h x| ≤ M) →
         homogeneous_solution G (ball 0 1) h →
         c1_holder_loc (ball 0 1) h α ∧
         ∀ r : ℝ, 0 < r → r < 1 →
           excess (ball 0 r) h ≤ ENNReal.ofReal (H * r ^ (1 + α)) *
             eLpNorm h ⊤ (volume.restrict (ball 0 1))) ∧
      (∀ p : ℝ, (n : ℝ) ≤ p →
       ∃ C : ℝ, 0 < C ∧
         ∀ F : Sym n → ℝ, in_family l L F →
         ∀ (x₀ : Point n) (R : ℝ), 0 < R → ∀ u f : Point n → ℝ,
           ContinuousOn u (closedBall x₀ R) →
           MemLp f (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) →
           lp_solution p F (ball x₀ R) u f →
           ∀ s r : ℝ, 0 < s → s < r → r ≤ R →
             excess (ball x₀ s) u ≤
               ENNReal.ofReal (H * (s / r) ^ (1 + α)) * excess (ball x₀ r) u +
               ENNReal.ofReal (C * r ^ (2 - (n : ℝ) / p)) *
                 eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball x₀ r))) ∧
      (∀ p : ℝ, (n : ℝ) < p → α < 1 - (n : ℝ) / p →
       ∀ Q m : ℝ, 1 < Q → Q ≤ (2 - (n : ℝ) / p) / (1 + α) →
         0 < m → H * Q ^ (-m) < 1 →
       ∃ C : ℝ, 0 < C ∧
         ∀ F : Sym n → ℝ, in_family l L F →
         ∀ (x₀ : Point n) (R : ℝ), 0 < R → ∀ u f : Point n → ℝ,
           ContinuousOn u (closedBall x₀ R) →
           MemLp f (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) →
           lp_solution p F (ball x₀ R) u f →
           ∃ b : Point n, HasGradientAt u b x₀ ∧
             affineError u x₀ b x₀ = 0 ∧
             ∀ x ∈ ball x₀ R, x ≠ x₀ →
               let d := dist x x₀
               let θ := excess (ball x₀ R) u / ENNReal.ofReal (R ^ (1 + α)) +
                 ENNReal.ofReal (R ^ (1 - (n : ℝ) / p - α)) *
                 eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball x₀ R))
               ENNReal.ofReal (affineError u x₀ b x) ≤
                 ENNReal.ofReal (C * d ^ (1 + α) * (1 + Real.log (R / d)) ^ m) * θ) ∧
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
                     eLpNorm f (ENNReal.ofReal p) (volume.restrict U))) ∧
      (∀ p : ℝ, (n : ℝ) < p → α = 1 - (n : ℝ) / p →
       ∀ A : ℝ, 0 < A → H * Real.exp (-A) < 1 → 2 * (1 + α) < A →
       ∃ C : ℝ, 0 < C ∧
         ∀ F : Sym n → ℝ, in_family l L F →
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
                 ENNReal.ofReal (C * d ^ (1 + α) * Real.exp (A * Real.sqrt (1 + Real.log (R / d)))) * θ) ∧
      (∀ p : ℝ, (n : ℝ) < p → α = 1 - (n : ℝ) / p →
       ∀ A : ℝ, 0 < A → H * Real.exp (-A) < 1 → 2 * (1 + α) < A →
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
                 ENNReal.ofReal (C ρ⁻¹ * d ^ α * Real.exp (A * Real.sqrt (1 + Real.log (D / d)))) *
                   (eLpNorm u ⊤ (volume.restrict U) +
                     eLpNorm f (ENNReal.ofReal p) (volume.restrict U))) := by
  intro n l L hn hl hlL
  obtain ⟨α,H,hα,hα1,hH,hreg⟩ := Foundation.homogeneous_estimate n l L hn hl hlL
  have hdec := fun G hG v hv hs => (hreg G hG v hv hs).2
  have hlog := fixed_pointwise_log n l L hn hl hlL α H hα hα1 hH hdec
  have hcrit := fixed_pointwise_critical n l L hn hl hlL α H hα hα1 hH hdec
  refine ⟨α,H,hα,hα1,hH,hreg,?_,hlog,?_,hcrit,?_⟩
  · intro p hp
    obtain ⟨C,hC,hs⟩ := fixed_two_scale hn hl hlL hH hp
    exact ⟨C,hC,hs α hα hdec⟩
  · intro p hp hσ Q m hQ hQη hm hμ
    exact interior_gradient_log_of_pointwise hα hm (hlog p hp hσ Q m hQ hQη hm hμ)
  · intro p hp hσ A hA hμ hgap
    exact interior_gradient_critical_of_pointwise hα hA (hcrit p hp hσ A hA hμ hgap)

end EndpointFN.Endpoint
end
