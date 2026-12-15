module

public import EndpointFN.Endpoint.ExpansionLog
public import EndpointFN.Endpoint.ExpansionCritical

/-! # Both conclusions for each given homogeneous pair -/

public section
open Set Metric MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace EndpointFN.Endpoint

theorem Intro_ball_log :
    ∀ (n : ℕ) (l L : ℝ), 2 ≤ n → 0 < l → l ≤ L →
    ∀ α H : ℝ, 0 < α → α < 1 → 1 ≤ H →
      (∀ G : Sym n → ℝ, in_family l L G →
       ∀ h : Point n → ℝ, (∃ M : ℝ, ∀ x ∈ ball (0 : Point n) 1, |h x| ≤ M) →
         homogeneous_solution G (ball 0 1) h →
         ∀ r : ℝ, 0 < r → r < 1 →
           excess (ball 0 r) h ≤ ENNReal.ofReal (H * r ^ (1 + α)) *
             eLpNorm h ⊤ (volume.restrict (ball 0 1))) →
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
             ∀ s : ℝ, 0 < s → s ≤ R → ∀ x ∈ ball x₀ s,
               let θ := excess (ball x₀ R) u / ENNReal.ofReal (R ^ (1 + α)) +
                 ENNReal.ofReal (R ^ (1 - (n : ℝ) / p - α)) *
                 eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball x₀ R))
               ENNReal.ofReal (affineError u x₀ b x) ≤
                 ENNReal.ofReal (C * s ^ (1 + α) * (1 + Real.log (R / s)) ^ m) * θ) := by
  intro n l L hn hl hlL α H hα _ hH hdec p hp hσ Q m hQ hQη hm hμ
  obtain ⟨C,hC,he⟩ := log_for_operator n l L hn hl hlL α H hα hH p hp hσ Q m hQ hQη hm hμ
  refine ⟨C,hC,?_⟩
  intro F hF x R hR u f hu hf hsol
  obtain ⟨b,hd,hzero,hball,hpt⟩ := he F hF (hdec F hF) x R hR u f hu hf hsol
  exact ⟨b,hd,hzero,hball⟩

theorem fixed_pointwise_log :
    ∀ (n : ℕ) (l L : ℝ), 2 ≤ n → 0 < l → l ≤ L →
    ∀ α H : ℝ, 0 < α → α < 1 → 1 ≤ H →
      (∀ G : Sym n → ℝ, in_family l L G →
       ∀ h : Point n → ℝ, (∃ M : ℝ, ∀ x ∈ ball (0 : Point n) 1, |h x| ≤ M) →
         homogeneous_solution G (ball 0 1) h →
         ∀ r : ℝ, 0 < r → r < 1 →
           excess (ball 0 r) h ≤ ENNReal.ofReal (H * r ^ (1 + α)) *
             eLpNorm h ⊤ (volume.restrict (ball 0 1))) →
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
                 ENNReal.ofReal (C * d ^ (1 + α) * (1 + Real.log (R / d)) ^ m) * θ) := by
  intro n l L hn hl hlL α H hα _ hH hdec p hp hσ Q m hQ hQη hm hμ
  obtain ⟨C,hC,he⟩ := log_for_operator n l L hn hl hlL α H hα hH p hp hσ Q m hQ hQη hm hμ
  refine ⟨C,hC,?_⟩
  intro F hF x R hR u f hu hf hsol
  obtain ⟨b,hd,hzero,hball,hpt⟩ := he F hF (hdec F hF) x R hR u f hu hf hsol
  exact ⟨b,hd,hzero,hpt⟩

theorem Intro_ball_critical :
    ∀ (n : ℕ) (l L : ℝ), 2 ≤ n → 0 < l → l ≤ L →
    ∀ α H : ℝ, 0 < α → α < 1 → 1 ≤ H →
      (∀ G : Sym n → ℝ, in_family l L G →
       ∀ h : Point n → ℝ, (∃ M : ℝ, ∀ x ∈ ball (0 : Point n) 1, |h x| ≤ M) →
         homogeneous_solution G (ball 0 1) h →
         ∀ r : ℝ, 0 < r → r < 1 →
           excess (ball 0 r) h ≤ ENNReal.ofReal (H * r ^ (1 + α)) *
             eLpNorm h ⊤ (volume.restrict (ball 0 1))) →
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
             ∀ s : ℝ, 0 < s → s ≤ R → ∀ x ∈ ball x₀ s,
               let θ := excess (ball x₀ R) u / ENNReal.ofReal (R ^ (1 + α)) +
                 eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball x₀ R))
               ENNReal.ofReal (affineError u x₀ b x) ≤
                 ENNReal.ofReal (C * s ^ (1 + α) * Real.exp (A * Real.sqrt (1 + Real.log (R / s)))) * θ) := by
  intro n l L hn hl hlL α H hα _ hH hdec p hp hσ A hA hμ hgap
  obtain ⟨C,hC,he⟩ := critical_for_operator n l L hn hl hlL α H hα hH p hp hσ A hA hμ hgap
  refine ⟨C,hC,?_⟩
  intro F hF x R hR u f hu hf hsol
  obtain ⟨b,hd,hzero,hball,hpt⟩ := he F hF (hdec F hF) x R hR u f hu hf hsol
  exact ⟨b,hd,hzero,hball⟩

theorem fixed_pointwise_critical :
    ∀ (n : ℕ) (l L : ℝ), 2 ≤ n → 0 < l → l ≤ L →
    ∀ α H : ℝ, 0 < α → α < 1 → 1 ≤ H →
      (∀ G : Sym n → ℝ, in_family l L G →
       ∀ h : Point n → ℝ, (∃ M : ℝ, ∀ x ∈ ball (0 : Point n) 1, |h x| ≤ M) →
         homogeneous_solution G (ball 0 1) h →
         ∀ r : ℝ, 0 < r → r < 1 →
           excess (ball 0 r) h ≤ ENNReal.ofReal (H * r ^ (1 + α)) *
             eLpNorm h ⊤ (volume.restrict (ball 0 1))) →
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
                 ENNReal.ofReal (C * d ^ (1 + α) * Real.exp (A * Real.sqrt (1 + Real.log (R / d)))) * θ) := by
  intro n l L hn hl hlL α H hα _ hH hdec p hp hσ A hA hμ hgap
  obtain ⟨C,hC,he⟩ := critical_for_operator n l L hn hl hlL α H hα hH p hp hσ A hA hμ hgap
  refine ⟨C,hC,?_⟩
  intro F hF x R hR u f hu hf hsol
  obtain ⟨b,hd,hzero,hball,hpt⟩ := he F hF (hdec F hF) x R hR u f hu hf hsol
  exact ⟨b,hd,hzero,hpt⟩

end EndpointFN.Endpoint
end
