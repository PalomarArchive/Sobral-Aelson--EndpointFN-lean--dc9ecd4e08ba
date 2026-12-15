module

public import EndpointFN.Foundation.PerronBasic
import EndpointFN.Foundation.PerronTranslation

/-! # Continuity of the Perron envelope from barriers on the frontier -/

public section

open Set Filter Metric
open scoped Topology

namespace EndpointFN.Foundation

variable {n : ℕ} {F : Sym n → ℝ} {U : Set (Point n)} {φ : Point n → ℝ}

/-- Compactness of the frontier lets us take one lower barrier for all nearby pairs.
Maxima are taken only finitely many times, so the resulting function is still a
continuous subsolution. -/
theorem exists_perron_uniform_barrier (hk : IsCompact (frontier U))
    (hne : (perronClass F U φ).Nonempty)
    (hb : ∀ z ∈ frontier U, ∀ r : ℝ, 0 < r →
      ∃ v ∈ perronClass F U φ, ∃ B : Point n → ℝ,
        Continuous B ∧ B z - v z ≤ r ∧
        ∀ u ∈ perronClass F U φ, ∀ y ∈ closure U, u y ≤ B y)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ v ∈ perronClass F U φ, ∃ δ : ℝ, 0 < δ ∧
      ∀ z ∈ frontier U, ∀ x ∈ closure U, ∀ y ∈ closure U, dist x z < δ → dist y z < δ →
        ∀ u ∈ perronClass F U φ, u y - ε ≤ v x := by
  let P := fun s : Set (Point n) => ∃ v ∈ perronClass F U φ, ∃ δ : ℝ, 0 < δ ∧
    ∀ z ∈ s, ∀ x ∈ closure U, ∀ y ∈ closure U, dist x z < δ → dist y z < δ →
      ∀ u ∈ perronClass F U φ, u y - ε ≤ v x
  apply hk.induction_on (p := P)
  · obtain ⟨v, hv⟩ := hne
    exact ⟨v, hv, 1, one_pos, fun _ hz => False.elim hz⟩
  · rintro s t hst ⟨v, hv, δ, hd, h⟩
    exact ⟨v, hv, δ, hd, fun z hz => h z (hst hz)⟩
  · rintro s t ⟨v, hv, δ, hd, hvd⟩ ⟨w, hw, γ, hg, hwg⟩
    refine ⟨fun y => max (v y) (w y), ⟨ordinary_subsolution_max hv.1 hw.1,
      hv.2.1.sup hw.2.1, fun y hy => max_le (hv.2.2 y hy) (hw.2.2 y hy)⟩,
      min δ γ, lt_min hd hg, ?_⟩
    intro z hz x hx y hy dx dy u hu
    rcases hz with hz | hz
    · exact (hvd z hz x hx y hy (lt_min_iff.mp dx).1
        (lt_min_iff.mp dy).1 u hu).trans (le_max_left _ _)
    · exact (hwg z hz x hx y hy (lt_min_iff.mp dx).2
        (lt_min_iff.mp dy).2 u hu).trans (le_max_right _ _)
  · intro z hz
    have hq : 0 < ε / 4 := by positivity
    obtain ⟨v, hv, B, hB, hvB, hmaj⟩ := hb z hz _ hq
    obtain ⟨a, ha, hva⟩ := Metric.continuousWithinAt_iff.mp
      (hv.2.1 z (frontier_subset_closure hz)) _ hq
    obtain ⟨b, hb', hBb⟩ := Metric.continuousAt_iff.mp (hB.continuousAt (x := z)) _ hq
    let δ := min a b / 2
    have hd : 0 < δ := by unfold δ; positivity
    refine ⟨ball z δ, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hd), v, hv, δ, hd, ?_⟩
    intro t ht x hx y hy dx dy u hu
    have haux (s : Point n) (hs : dist s t < δ) : dist s z < min a b := by
      apply lt_of_le_of_lt (dist_triangle s t z)
      change dist t z < δ at ht
      unfold δ at ht hs
      linarith only [hs, ht]
    have h1 := hva hx (lt_min_iff.mp (haux x dx)).1
    have h2 := hBb (lt_min_iff.mp (haux y dy)).2
    rw [Real.dist_eq, abs_lt] at h1 h2
    linarith only [h1.1, h2.2, hvB, hmaj u hu y hy, hε]

/-- The envelope inherits a modulus on the entire closure, including pairs
straddling the thin boundary layer. -/
theorem uniformContinuousOn_perronEnvelope (hk : IsCompact (frontier U))
    (hne : (perronClass F U φ).Nonempty)
    (hbd : ∀ x ∈ closure U, BddAbove (Set.image (fun w => w x) (perronClass F U φ)))
    (hb : ∀ z ∈ frontier U, ∀ r : ℝ, 0 < r →
      ∃ v ∈ perronClass F U φ, ∃ B : Point n → ℝ,
        Continuous B ∧ B z - v z ≤ r ∧
        ∀ u ∈ perronClass F U φ, ∀ y ∈ closure U, u y ≤ B y) :
    UniformContinuousOn (perronEnvelope F U φ) (closure U) := by
  apply Metric.uniformContinuousOn_iff.mpr
  intro ε hε
  obtain ⟨v, hv, δ, hd, hδ⟩ := exists_perron_uniform_barrier hk hne hb _ (half_pos hε)
  have hle : ∀ x ∈ closure U, ∀ y ∈ closure U, dist x y < δ →
      perronEnvelope F U φ y ≤ perronEnvelope F U φ x + ε / 2 := by
    intro x hx y hy hxy
    apply perronEnvelope_le hne
    intro u hu
    let a := y - x
    have he : x + a = y := add_sub_cancel _ _
    have ha : ‖a‖ < δ := by rwa [← dist_eq_norm, dist_comm]
    apply sub_le_iff_le_add.mp
    rw [← he]
    apply perron_translate_le hu hv a (ε/2) _ hx (he.symm ▸ hy) (hbd x hx)
    intro z hz hz' h
    have hd' : dist z (z+a) < δ := by rwa [dist_self_add_right]
    rcases h with h | h
    · exact hδ z h z hz (z+a) hz' (by simpa using hd) (by rwa [dist_comm]) u hu
    · exact hδ (z+a) h z hz (z+a) hz' hd' (by simpa using hd) u hu
  refine ⟨δ, hd, ?_⟩
  intro x hx y hy hxy
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [hle x hx y hy hxy, hle y hy x hx
    (show dist y x < δ by rwa [dist_comm]), hε]

end EndpointFN.Foundation
end
