module

public import EndpointFN.Foundation.BarrierReduction
import EndpointFN.Foundation.ContinuousBarriers
import EndpointFN.Foundation.ContinuousBarrierReduction

/-! # The one-sided ABP inequality for the Sobolev tests -/

public section

open Set MeasureTheory Metric
open scoped ENNReal

namespace EndpointFN.Foundation

variable {n : ℕ} {p l L : ℝ}

/-- Strong barriers for arbitrary nonnegative data. The size is controlled
in the dimension norm and the local derivatives belong to the original Lᵖ. -/
theorem exists_strong_barriers (hn : 2 ≤ n) (hl : 0 < l) (hlL : l ≤ L)
    (hp : (n : ℝ) ≤ p) :
    ∃ K : ℝ, 0 < K ∧
    ∀ b : Point n → ℝ, MemLp b (ENNReal.ofReal p) (volume.restrict (ball 0 1)) →
      (∀ᵐ x ∂volume.restrict (ball 0 1), 0 ≤ b x) →
      ∃ (v : Point n → ℝ) (H : Point n → Sym n), sobolev_test p (ball 0 1) v H ∧
        ContinuousOn v (closedBall 0 1) ∧ (∀ x ∈ closedBall 0 1, 0 ≤ v x) ∧
        (∀ᵐ x ∂volume.restrict (ball 0 1), pucci L l (H x) ≤ -b x) ∧
        ∀ x ∈ ball 0 1, v x ≤ K * (eLpNorm b n (volume.restrict (ball 0 1))).toReal := by
  obtain ⟨K,hK,hbar⟩ := exists_continuous_barriers hn hl hlL hp
  exact ⟨K * 3,by positivity,strong_barrier_of_continuous hn hl hlL hp hK hbar⟩

/-- Uniform ABP with the raw n-norm. The inequalities hold at every point
of the open ball, for either sign of the replacement difference. -/
theorem exists_lp_abp (hn : 2 ≤ n) (hl : 0 < l) (hlL : l ≤ L)
    (hp : (n : ℝ) ≤ p) :
    ∃ K : ℝ, 0 < K ∧ ∀ b u : Point n → ℝ,
      MemLp b (ENNReal.ofReal p) (volume.restrict (ball 0 1)) →
      (∀ᵐ x ∂volume.restrict (ball 0 1), 0 ≤ b x) →
      ContinuousOn u (closedBall 0 1) →
      lp_subsolution p (pucci L l) (ball 0 1) u (fun x => -b x) →
      (∀ x ∈ frontier (ball 0 1), u x ≤ 0) →
      ∀ x ∈ ball 0 1, u x ≤ K * (eLpNorm b n (volume.restrict (ball 0 1))).toReal := by
  obtain ⟨K,hK,hbar⟩ := exists_strong_barriers hn hl hlL hp
  refine ⟨K,hK,lp_abp_of_barriers hn hl hlL ?_⟩
  intro b hb hpos
  obtain ⟨v,H,hv,hvc,hvb,ha,hbound⟩ := hbar b hb hpos
  exact ⟨v,H,hv,hvc,fun x hx => hvb x (sphere_subset_closedBall hx),ha,hbound⟩

end EndpointFN.Foundation
end
