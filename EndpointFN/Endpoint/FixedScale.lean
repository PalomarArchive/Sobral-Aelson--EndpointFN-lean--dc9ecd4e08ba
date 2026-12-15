module

public import EndpointFN.Endpoint.Operator

/-! # Uniformity in the homogeneous exponent -/

public section
open Set Metric MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace EndpointFN.Endpoint

theorem fixed_two_scale {n : ℕ} {l L H p : ℝ} (hn : 2 ≤ n)
    (hl : 0 < l) (hlL : l ≤ L) (hH : 1 ≤ H) (hp : (n : ℝ) ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ α : ℝ, 0 < α →
      (∀ G : Sym n → ℝ, in_family l L G →
       ∀ h : Point n → ℝ, (∃ M : ℝ, ∀ x ∈ ball (0 : Point n) 1, |h x| ≤ M) →
         homogeneous_solution G (ball 0 1) h →
         ∀ r : ℝ, 0 < r → r < 1 →
           excess (ball 0 r) h ≤ ENNReal.ofReal (H * r ^ (1 + α)) *
             eLpNorm h ⊤ (volume.restrict (ball 0 1))) →
         ∀ F : Sym n → ℝ, in_family l L F →
         ∀ (x₀ : Point n) (R : ℝ), 0 < R → ∀ u f : Point n → ℝ,
           ContinuousOn u (closedBall x₀ R) →
           MemLp f (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) →
           lp_solution p F (ball x₀ R) u f →
           ∀ s r : ℝ, 0 < s → s < r → r ≤ R →
             excess (ball x₀ s) u ≤
               ENNReal.ofReal (H * (s / r) ^ (1 + α)) * excess (ball x₀ r) u +
               ENNReal.ofReal (C * r ^ (2 - (n : ℝ) / p)) *
                 eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball x₀ r)) := by
  obtain ⟨C,hC,hs⟩ := two_scale_for_operator hn hl hlL hH hp
  exact ⟨C,hC,fun α hα hdec F hF => hs α hα F hF (hdec F hF)⟩

end EndpointFN.Endpoint
end
