module

public import EndpointFN.Endpoint.Pointwise
public import EndpointFN.Endpoint.InteriorGradient

/-! # Localized estimates on the union of the outer balls -/

public section
open Set Metric MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace EndpointFN.Endpoint

theorem D3_local_log :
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
       ∃ C : ℝ → ℝ, (∀ t : ℝ, 0 < t → 0 < C t) ∧
         ∀ F : Sym n → ℝ, in_family l L F →
         ∀ U : Set (Point n), IsOpen U → ∀ u f : Point n → ℝ,
           MemLp f (ENNReal.ofReal p) (volume.restrict U) → lp_solution p F U u f →
           (∀ y ∈ U, DifferentiableAt ℝ u y) ∧
           ∀ K : Set (Point n), inside K U →
             let ρ := interiorRadius K U
             let D := Metric.diam K + 2 * ρ
             let W := ⋃ y ∈ K, ball y (2 * ρ)
             eLpNorm u ⊤ (volume.restrict W) < ⊤ ∧
             eLpNorm f (ENNReal.ofReal p) (volume.restrict W) < ⊤ ∧
             ∀ x ∈ K, ∀ z ∈ K, x ≠ z →
               let d := dist x z
               edist (gradient u x) (gradient u z) ≤
                 ENNReal.ofReal (C ρ⁻¹ * d ^ α * (1 + Real.log (D / d)) ^ m) *
                   (eLpNorm u ⊤ (volume.restrict W) +
                     eLpNorm f (ENNReal.ofReal p) (volume.restrict W))) := by
  intro n l L hn hl hlL α H hα hα1 hH hdec p hp hσ Q m hQ hQη hm hμ
  exact local_gradient_log_of_pointwise hα hm
    (fixed_pointwise_log n l L hn hl hlL α H hα hα1 hH hdec p hp hσ Q m hQ hQη hm hμ)

theorem D3_local_critical :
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
       ∃ C : ℝ → ℝ, (∀ t : ℝ, 0 < t → 0 < C t) ∧
         ∀ F : Sym n → ℝ, in_family l L F →
         ∀ U : Set (Point n), IsOpen U → ∀ u f : Point n → ℝ,
           MemLp f (ENNReal.ofReal p) (volume.restrict U) → lp_solution p F U u f →
           (∀ y ∈ U, DifferentiableAt ℝ u y) ∧
           ∀ K : Set (Point n), inside K U →
             let ρ := interiorRadius K U
             let D := Metric.diam K + 2 * ρ
             let W := ⋃ y ∈ K, ball y (2 * ρ)
             eLpNorm u ⊤ (volume.restrict W) < ⊤ ∧
             eLpNorm f (ENNReal.ofReal p) (volume.restrict W) < ⊤ ∧
             ∀ x ∈ K, ∀ z ∈ K, x ≠ z →
               let d := dist x z
               edist (gradient u x) (gradient u z) ≤
                 ENNReal.ofReal (C ρ⁻¹ * d ^ α * Real.exp (A * Real.sqrt (1 + Real.log (D / d)))) *
                   (eLpNorm u ⊤ (volume.restrict W) +
                     eLpNorm f (ENNReal.ofReal p) (volume.restrict W))) := by
  intro n l L hn hl hlL α H hα hα1 hH hdec p hp hσ A hA hμ hgap
  exact local_gradient_critical_of_pointwise hα hA
    (fixed_pointwise_critical n l L hn hl hlL α H hα hα1 hH hdec p hp hσ A hA hμ hgap)

end EndpointFN.Endpoint
end
