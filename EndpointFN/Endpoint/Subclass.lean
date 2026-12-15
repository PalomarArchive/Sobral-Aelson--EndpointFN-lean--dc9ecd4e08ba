module

public import EndpointFN.Endpoint.ExpansionLog
public import EndpointFN.Endpoint.ExpansionCritical

/-! # Quantitative subclass consequences of the single-operator estimates -/

public section
open Set Metric MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace EndpointFN.Endpoint

theorem class_pointwise_log :
    ∀ (n : ℕ) (l L : ℝ), 2 ≤ n → 0 < l → l ≤ L →
    ∀ α H : ℝ, 0 < α → α < 1 → 1 ≤ H →
    ∀ p : ℝ, (n : ℝ) < p → α < 1 - (n : ℝ) / p →
    ∀ Q m : ℝ, 1 < Q → Q ≤ (2 - (n : ℝ) / p) / (1 + α) →
      0 < m → H * Q ^ (-m) < 1 →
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
                ENNReal.ofReal (R ^ (1 - (n : ℝ) / p - α)) *
                eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball x₀ R))
              ENNReal.ofReal (affineError u x₀ b x) ≤
                ENNReal.ofReal (C * d ^ (1 + α) * (1 + Real.log (R / d)) ^ m) * θ := by
  intro n l L hn hl hlL α H hα _ hH p hp hσ Q m hQ hQη hm hμ
  obtain ⟨C,hC,he⟩ := log_for_operator n l L hn hl hlL α H hα hH p hp hσ Q m hQ hQη hm hμ
  refine ⟨C,hC,?_⟩
  intro S hS hdec F hmem x R hR u f hu hf hsol
  obtain ⟨b,hd,hzero,hball,hpt⟩ := he F (hS F hmem) (hdec F hmem) x R hR u f hu hf hsol
  exact ⟨b,hd,hzero,hpt⟩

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
                ENNReal.ofReal (C * d ^ (1 + α) * Real.exp (A * Real.sqrt (1 + Real.log (R / d)))) * θ := by
  intro n l L hn hl hlL α H hα _ hH p hp hσ A hA hμ hgap
  obtain ⟨C,hC,he⟩ := critical_for_operator n l L hn hl hlL α H hα hH p hp hσ A hA hμ hgap
  refine ⟨C,hC,?_⟩
  intro S hS hdec F hmem x R hR u f hu hf hsol
  obtain ⟨b,hd,hzero,hball,hpt⟩ := he F (hS F hmem) (hdec F hmem) x R hR u f hu hf hsol
  exact ⟨b,hd,hzero,hpt⟩

end EndpointFN.Endpoint
end
