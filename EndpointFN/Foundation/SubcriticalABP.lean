module

public import EndpointFN.Foundation.MaximalCover
public import EndpointFN.Foundation.PerronRhsBasic
import EndpointFN.Foundation.SourceLevels
import EndpointFN.Foundation.SubcriticalLevels
import EndpointFN.Foundation.LocalizedLevels

/-! # Maximum estimate below the dimension exponent

A single point with controlled averages on the doubled ball suffices. Only
continuous right-hand sides enter here. The lower exponent permits the
strong maximal estimate even when the desired Sobolev exponent equals n.
-/

public section

open Set Metric

namespace EndpointFN.Foundation

variable {n : ℕ} {l L : ℝ}

theorem exists_subcritical_abp (hn : 2 ≤ n) (hl : 0 < l) (hlL : l ≤ L) :
    ∃ q : ℝ, 1 < q ∧ q < n ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (x z : Point n) (r t : ℝ) (f u : Point n → ℝ), 0 < r → 0 < t →
      Continuous f → (∀ y, 0 ≤ f y) → z ∈ ball x (2*r) →
      z ∉ high_average (fun y => f y ^ q) (t^q) →
      ContinuousOn u (closedBall x r) →
      ordinary_subsolution_rhs (pucci L l) (ball x r) u (-f) →
      (∀ y ∈ frontier (ball x r), u y ≤ 0) →
      ∀ y ∈ closedBall x r, u y ≤ C * r^2 * t := by
  obtain ⟨D,hD,C,hC,hest⟩ := exists_pucci_abp_of_levels hn hl hlL
  obtain ⟨q,hq,hqn,hqD⟩ := exists_subcritical_exponent hn hD
  refine ⟨q,hq,hqn,C * 2^n,by positivity,?_⟩
  intro x z r t f u hr ht hc hf hz hgood huc hu hb y hy
  obtain ⟨g,hgc,hgp,hgs,he,hlev⟩ :=
    exists_localized_levels hq (by linarith : 0 < D) (by linarith : 0 < 3/2*D)
      hqD hr ht hc hf hz hgood
  have hs : ordinary_subsolution_rhs (pucci L l) (ball x r) u (-g) := by
    refine ⟨hu.1,hu.2.1,?_⟩
    intro a ha w hw H hH hm
    rw [Pi.neg_apply,he ha]
    exact hu.2.2 a ha w hw H hH hm
  exact (hest _ (by linarith : 1 < 3/2*D) le_rfl x r _ g hr (by positivity)
    hgc hgp hgs hlev u huc hs hb y hy).trans_eq (by ring)

end EndpointFN.Foundation
end
