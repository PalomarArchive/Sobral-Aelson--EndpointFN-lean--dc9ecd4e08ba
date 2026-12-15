module

public import EndpointFN.Frozen.LpSolution
import EndpointFN.Foundation.Cutoff
import EndpointFN.Foundation.Viscosity

/-! # Local and ambient Sobolev testing

Only the Sobolev regularity of the test is required on the ambient domain.
The strict inequality still only needs to hold on an open neighborhood of the contact.
-/

public section

open Set MeasureTheory Filter
open scoped Topology

namespace EndpointFN.Foundation

variable {n : ℕ} {p : ℝ} {F : Sym n → ℝ} {U : Set (Point n)}
  {u f : Point n → ℝ}

/-- Ambient testing and the local formulation give the same equation. -/
theorem lp_solution_iff_ambient :
    lp_solution p F U u f ↔
    0 < p ∧ IsOpen U ∧ ContinuousOn u U ∧
      ∀ (v : Point n → ℝ) (H : Point n → Sym n), sobolev_test p U v H →
      ∀ V : Set (Point n), IsOpen V → V ⊆ U → ∀ ε : ℝ, 0 < ε →
        ((∀ᵐ x ∂volume.restrict V, F (H x) ≤ f x - ε) →
          ∀ y ∈ V, ¬ IsLocalMaxOn (u - v) U y) ∧
        ((∀ᵐ x ∂volume.restrict V, f x + ε ≤ F (H x)) →
          ∀ y ∈ V, ¬ IsLocalMinOn (u - v) U y) := by
  constructor
  · intro hu
    refine ⟨hu.1, hu.2.1, hu.2.2.1, ?_⟩
    intro v H hv V hV hVU ε hε
    obtain ⟨hm, hn⟩ := hu.2.2.2 V hV hVU v H (restrict_sobolev_test hv hV hVU) ε hε
    exact ⟨fun hb y hy h => hm hb y hy (h.mono hVU),
      fun hb y hy h => hn hb y hy (h.mono hVU)⟩
  · rintro ⟨hp, hU, hu, ht⟩
    refine ⟨hp, hU, hu, ?_⟩
    intro V hV hVU v H hv ε hε
    have extend (y : Point n) (hy : y ∈ V) :
        ∃ W : Set (Point n), IsOpen W ∧ y ∈ W ∧ W ⊆ V ∧
          ∃ w J, sobolev_test p U w J ∧ (u - v) =ᶠ[𝓝 y] (u - w) ∧ EqOn J H W := by
      obtain ⟨W, hW, hyW, hs, w, J, hw, he, hJ⟩ := exists_sobolev_test_extension hv hU hVU hy
      refine ⟨W, hW, hyW, hs, w, J, hw, ?_, hJ⟩
      filter_upwards [hW.mem_nhds hyW] with z hz
      simp only [Pi.sub_apply, he hz]
    constructor
    · intro hb y hy hm
      obtain ⟨W, hW, hyW, hs, w, J, hw, he, hJ⟩ := extend y hy
      apply (ht w J hw W hW (hs.trans hVU) ε hε).1 _ y hyW
        (((hm.isLocalMax (hV.mem_nhds hy)).congr he).isLocalMaxOn U)
      filter_upwards [ae_restrict_mem hW.measurableSet,
        ae_restrict_of_ae_restrict_of_subset hs hb] with z hz hbz
      rwa [hJ hz]
    · intro hb y hy hm
      obtain ⟨W, hW, hyW, hs, w, J, hw, he, hJ⟩ := extend y hy
      apply (ht w J hw W hW (hs.trans hVU) ε hε).2 _ y hyW
        (((hm.isLocalMin (hV.mem_nhds hy)).congr he).isLocalMinOn U)
      filter_upwards [ae_restrict_mem hW.measurableSet,
        ae_restrict_of_ae_restrict_of_subset hs hb] with z hz hbz
      rwa [hJ hz]

end EndpointFN.Foundation
end
