module

public import EndpointFN.Foundation.SourceIteration
import EndpointFN.Foundation.SourceContraction

/-! # Iterated source decay for the maximal Pucci operator -/

public section

open Set Metric MeasureTheory

namespace EndpointFN.Foundation

/-- A support volume decrease by Dⁿ pays for a factor two in the ABP bound. -/
theorem exists_iterated_source_bound {n : ℕ} {l L : ℝ} (hn : 2 ≤ n) (hl : 0 < l)
    (hlL : l ≤ L) :
    ∃ D : ℝ, 2 ≤ D ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (k : ℕ) (x : Point n) (r A : ℝ) (f u : Point n → ℝ),
      0 < r → 0 < A → Continuous f → (∀ y, 0 ≤ f y) → tsupport f ⊆ closedBall x (2 * r) →
      volume.real (tsupport f) ≤ (r / D ^ k) ^ n * volume.real (ball (0 : Point n) 1) →
      (∫ y, f y ^ n) ≤ A ^ n * volume.real (ball (0 : Point n) 1) →
      ContinuousOn u (closedBall x (4 * r)) →
      ordinary_subsolution_rhs (pucci L l) (ball x (4 * r)) u (-f) →
      (∀ y ∈ frontier (ball x (4 * r)), u y ≤ 0) →
      ∀ y ∈ closedBall x (4 * r), u y ≤ C * r * (A / 2 ^ k) := by
  obtain ⟨D, hD, hstep⟩ := exists_source_contraction hn hl hlL
  exact ⟨D, hD, exists_iterated_source_bound_of_contraction hn hl hlL hD hstep⟩

end EndpointFN.Foundation

end
