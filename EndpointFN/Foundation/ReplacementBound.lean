module

public import EndpointFN.Foundation.BarrierReduction
import EndpointFN.Foundation.RoughABP

/-! # Lemma 3.1 with the original test exponent throughout -/

public section

open Set MeasureTheory Metric
open scoped ENNReal

namespace EndpointFN.Foundation

theorem homogeneous_replacement :
    ∀ (n : ℕ) (l L p : ℝ), 2 ≤ n → 0 < l → l ≤ L → (n : ℝ) ≤ p →
    ∃ C : ℝ, 0 < C ∧
      ∀ G : Sym n → ℝ, in_family l L G →
      ∀ g w h : Point n → ℝ,
        MemLp g (ENNReal.ofReal p) (volume.restrict (ball 0 1)) →
        ContinuousOn w (closedBall 0 1) → ContinuousOn h (closedBall 0 1) →
        lp_solution p G (ball 0 1) w g → homogeneous_solution G (ball 0 1) h →
        EqOn w h (frontier (ball 0 1)) →
        eLpNorm (w - h) ⊤ (volume.restrict (ball 0 1)) ≤
          ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal p) (volume.restrict (ball 0 1)) := by
  intro n l L p hn hl hlL hp
  obtain ⟨K,hK,hbar⟩ := exists_strong_barriers hn hl hlL hp
  apply replacement_of_barriers hn hl hlL hp hK
  intro b hb hpos
  obtain ⟨v,H,hv,hvc,hvb,ha,hbound⟩ := hbar b hb hpos
  exact ⟨v,H,hv,hvc,fun x hx => hvb x (sphere_subset_closedBall hx),ha,hbound⟩

end EndpointFN.Foundation
end
