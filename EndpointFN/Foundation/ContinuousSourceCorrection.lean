module

public import EndpointFN.Frozen.SobolevTest
public import EndpointFN.Frozen.Pucci
import EndpointFN.Foundation.ABPNorm
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! # Continuous approximation with a small Sobolev correction

Approximation is at the dimension exponent on the unit ball. Compact
support of the approximating function ensures that the absolute error
remains in the higher exponent required by the barrier estimate.
-/

public section

open Set Filter MeasureTheory Metric
open scoped ENNReal

namespace EndpointFN.Foundation

/-- One strong correction dominates the source error with both signs. -/
theorem exists_continuous_source_correction {n : ℕ} {p l L K : ℝ}
    (hn : 2 ≤ n) (hp : (n : ℝ) ≤ p) (hK : 0 < K)
    (hbar : ∀ b : Point n → ℝ, MemLp b (ENNReal.ofReal p) (volume.restrict (ball 0 1)) →
      (∀ᵐ x ∂volume.restrict (ball 0 1), 0 ≤ b x) →
      ∃ (v : Point n → ℝ) (H : Point n → Sym n), sobolev_test p (ball 0 1) v H ∧
        ContinuousOn v (closedBall 0 1) ∧ (∀ x ∈ closedBall 0 1, 0 ≤ v x) ∧
        (∀ᵐ x ∂volume.restrict (ball 0 1), pucci L l (H x) ≤ -b x) ∧
        ∀ x ∈ ball 0 1, v x ≤ K * (eLpNorm b n (volume.restrict (ball 0 1))).toReal)
    {g : Point n → ℝ} (hg : MemLp g (ENNReal.ofReal p) (volume.restrict (ball 0 1)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f B : Point n → ℝ, Continuous f ∧ ContinuousOn B (closedBall 0 1) ∧
      (∀ x ∈ ball 0 1, 0 ≤ B x ∧ B x ≤ ε) ∧
      ∃ H : Point n → Sym n, sobolev_test p (ball 0 1) B H ∧
        (∀ᵐ x ∂volume.restrict (ball 0 1), pucci L l (H x) ≤ -|g x - f x|) := by
  have hgn := (memLp_and_eLpNorm_le_unitBall hn hp hg).1
  have hδ := div_pos hε hK
  obtain ⟨f, hs, he, hc, _⟩ := hgn.exists_hasCompactSupport_eLpNorm_sub_le
    (ENNReal.natCast_ne_top n) (ENNReal.ofReal_pos.mpr hδ).ne'
  have hfp : MemLp f (ENNReal.ofReal p) (volume.restrict (ball 0 1)) :=
    hc.memLp_of_hasCompactSupport hs
  obtain ⟨hm, habs⟩ := memLp_abs_and_eLpNorm_eq_unitBall (hg.sub hfp)
  obtain ⟨B, H, hB, hBc, hB0, hH, hBb⟩ := hbar _ hm (Eventually.of_forall fun _ => abs_nonneg _)
  refine ⟨f, B, hc, hBc, ?_, H, hB, hH⟩
  intro x hx
  refine ⟨hB0 x (ball_subset_closedBall hx), (hBb x hx).trans ?_⟩
  rw [habs, mul_comm]
  apply (le_div_iff₀ hK).mp
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hδ.le)

end EndpointFN.Foundation

end
