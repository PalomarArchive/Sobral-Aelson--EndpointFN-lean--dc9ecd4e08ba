module

public import EndpointFN.Endpoint.Operator
public import EndpointFN.Endpoint.WeightedExpansion
import EndpointFN.Analysis.Reconstruction
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import EndpointFN.Analysis.Logarithmic

/-! # One Taylor plane for the logarithmic estimate -/

public section
open Set Metric MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace EndpointFN.Endpoint

theorem log_for_operator :
    ∀ (n : ℕ) (l L : ℝ), 2 ≤ n → 0 < l → l ≤ L →
    ∀ α H : ℝ, 0 < α → 1 ≤ H →
    ∀ p : ℝ, (n : ℝ) < p → α < 1 - (n : ℝ) / p →
    ∀ Q m : ℝ, 1 < Q → Q ≤ (2 - (n : ℝ) / p) / (1 + α) →
      0 < m → H * Q ^ (-m) < 1 →
    ∃ C : ℝ, 0 < C ∧
      ∀ F : Sym n → ℝ, in_family l L F →
        (∀ h : Point n → ℝ,
          (∃ M : ℝ, ∀ x ∈ ball (0 : Point n) 1, |h x| ≤ M) →
          homogeneous_solution F (ball 0 1) h →
          ∀ r : ℝ, 0 < r → r < 1 →
            excess (ball 0 r) h ≤ ENNReal.ofReal (H * r ^ (1 + α)) *
              eLpNorm h ⊤ (volume.restrict (ball 0 1))) →
        ∀ (x₀ : Point n) (R : ℝ), 0 < R → ∀ u f : Point n → ℝ,
          ContinuousOn u (closedBall x₀ R) →
          MemLp f (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) →
          lp_solution p F (ball x₀ R) u f →
          ∃ b : Point n, HasGradientAt u b x₀ ∧
            affineError u x₀ b x₀ = 0 ∧
            let θ := excess (ball x₀ R) u / ENNReal.ofReal (R ^ (1 + α)) +
                ENNReal.ofReal (R ^ (1 - (n : ℝ) / p - α)) *
                eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball x₀ R))
            (∀ s : ℝ, 0 < s → s ≤ R → ∀ x ∈ ball x₀ s,
              ENNReal.ofReal (affineError u x₀ b x) ≤
                ENNReal.ofReal (C * s ^ (1 + α) * (1 + Real.log (R / s)) ^ m) * θ) ∧
            ∀ x ∈ ball x₀ R, x ≠ x₀ →
              let d := dist x x₀
              ENNReal.ofReal (affineError u x₀ b x) ≤
                ENNReal.ofReal (C * d ^ (1 + α) * (1 + Real.log (R / d)) ^ m) * θ := by
  intro n l L hn hl hlL α H hα hH p hp hσ Q m hQ hQη hm hμ
  obtain ⟨C,hC,hs⟩ := two_scale_for_operator hn hl hlL hH hp.le
  have hβ : 0 < 1 + α := by positivity
  have hη : 1 + α < 2 - (n : ℝ) / p := by linarith
  obtain ⟨B,hB,hi⟩ := Analysis.campanato_log H _ _ Q m hH hβ hη hQ hQη hm hμ
  obtain ⟨K,hK,hr⟩ := Analysis.reconstruct_log hα hm
  refine ⟨K * B * (1 + C), by positivity, ?_⟩
  intro F hF hdec x R hR u f hu hf hsol
  have h := weighted_expansion hH hC hB hK hR hu hf (hs α hα F hF hdec x R hR u f hu hf hsol)
    (fun s => (1 + Real.log (R / s)) ^ m)
    (fun s h => Real.rpow_nonneg (zero_le_one.trans (Analysis.one_le_logWeight ⟨s,h⟩)) _)
    (fun D hD => hi R D hR hD) (fun M => hr n u x R M hR)
  rw [show 2 - (n : ℝ) / p - (1 + α) = 1 - (n : ℝ) / p - α by ring] at h
  exact h

end EndpointFN.Endpoint
end
