module

public import EndpointFN.Foundation.PerronRhsClass
import EndpointFN.Foundation.PerronRhsTranslation
import Mathlib.Tactic.Linarith

/-! # Continuity of the Perron envelope for a continuous source -/

public section

open Set Filter Metric
open scoped Topology

namespace EndpointFN.Foundation

variable {n : ℕ} {F : Sym n → ℝ} {U : Set (Point n)} {φ g : Point n → ℝ}

/-- Compactness of the frontier lets us take one lower barrier for all nearby pairs.
Maxima are taken only finitely many times, so the resulting function is still a
continuous subsolution. -/
theorem exists_perron_rhs_uniform_barrier (hk : IsCompact (frontier U))
    (hne : (perronClassRhs F U φ g).Nonempty)
    (hb : ∀ z ∈ frontier U, ∀ r : ℝ, 0 < r →
      ∃ v ∈ perronClassRhs F U φ g, ∃ B : Point n → ℝ,
        Continuous B ∧ B z - v z ≤ r ∧
        ∀ u ∈ perronClassRhs F U φ g, ∀ y ∈ closure U, u y ≤ B y)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ v ∈ perronClassRhs F U φ g, ∃ δ : ℝ, 0 < δ ∧
      ∀ z ∈ frontier U, ∀ x ∈ closure U, ∀ y ∈ closure U, dist x z < δ → dist y z < δ →
        ∀ u ∈ perronClassRhs F U φ g, u y - ε ≤ v x := by
  let P := fun s : Set (Point n) => ∃ v ∈ perronClassRhs F U φ g, ∃ δ : ℝ, 0 < δ ∧
    ∀ z ∈ s, ∀ x ∈ closure U, ∀ y ∈ closure U, dist x z < δ → dist y z < δ →
      ∀ u ∈ perronClassRhs F U φ g, u y - ε ≤ v x
  apply hk.induction_on (p := P)
  · obtain ⟨v, hv⟩ := hne
    exact ⟨v, hv, 1, one_pos, fun _ hz => False.elim hz⟩
  · rintro s t hst ⟨v, hv, δ, hd, h⟩
    exact ⟨v, hv, δ, hd, fun z hz => h z (hst hz)⟩
  · rintro s t ⟨v, hv, δ, hd, hvd⟩ ⟨w, hw, γ, hg, hwg⟩
    refine ⟨fun y => max (v y) (w y), ⟨ordinary_subsolution_rhs_max hv.1 hw.1,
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

/-- Split the available error between the boundary barriers and the quadratic
correction. Uniform continuity of g determines the admissible translation size. -/
theorem uniformContinuousOn_perronEnvelopeRhs {l L : ℝ} (hn : 0 < n) (hl : 0 < l)
    (hF : elliptic l L F) (hk : IsCompact (closure U)) (hg : ContinuousOn g (closure U))
    (hne : (perronClassRhs F U φ g).Nonempty)
    (hbd : ∀ x ∈ closure U, BddAbove (Set.image (fun w => w x) (perronClassRhs F U φ g)))
    (hb : ∀ z ∈ frontier U, ∀ r : ℝ, 0 < r →
      ∃ v ∈ perronClassRhs F U φ g, ∃ B : Point n → ℝ,
        Continuous B ∧ B z - v z ≤ r ∧
        ∀ u ∈ perronClassRhs F U φ g, ∀ y ∈ closure U, u y ≤ B y) :
    UniformContinuousOn (perronEnvelopeRhs F U φ g) (closure U) := by
  apply Metric.uniformContinuousOn_iff.mpr
  intro ε hε
  have hfr := hk.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hq : 0 < ε / 4 := by positivity
  obtain ⟨v, hv, δ, hd, hδ⟩ := exists_perron_rhs_uniform_barrier hfr hne hb _ hq
  obtain ⟨M, hM, hbound⟩ := hk.isBounded.exists_pos_norm_le
  let t := (ε / 4) / M ^ 2
  have ht : 0 < t := div_pos hq (sq_pos_of_pos hM)
  have hc (z) (hz : z ∈ closure U) : t * ‖z‖ ^ 2 ≤ ε / 4 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) (hbound z hz) 2) ht.le).trans_eq
      (div_mul_cancel₀ (ε / 4) (sq_pos_of_pos hM).ne')
  have hgap : 0 < l * ((2*t) * (n : ℝ)) := by positivity
  obtain ⟨η, hη, hosc⟩ := Metric.uniformContinuousOn_iff.mp
    (hk.uniformContinuousOn_of_continuous hg) _ hgap
  have hle : ∀ x ∈ closure U, ∀ y ∈ closure U, dist x y < min δ η →
      perronEnvelopeRhs F U φ g y ≤ perronEnvelopeRhs F U φ g x + ε / 2 := by
    intro x hx y hy hxy
    apply perronEnvelopeRhs_le hne
    intro u hu
    let a := y - x
    have he : x + a = y := add_sub_cancel _ _
    have ha : ‖a‖ < min δ η := by rwa [← dist_eq_norm, dist_comm]
    have hdist (z : Point n) : dist z (z+a) < min δ η := by rwa [dist_self_add_right]
    apply sub_le_iff_le_add.mp
    rw [← he]
    apply perron_rhs_translate_le hF hu hv a (ε/2) t ht.le _ _ hx (he.symm ▸ hy) (hbd x hx)
    · intro z hz hz'
      have h := hosc z (subset_closure hz) (z+a) (subset_closure hz') (lt_min_iff.mp (hdist z)).2
      rw [Real.dist_eq, abs_lt] at h
      linarith only [h.2]
    · intro z hz hz' h
      have hd' := (lt_min_iff.mp (hdist z)).1
      have hvz : u (z+a) - ε/4 ≤ v z := by
        rcases h with h | h
        · exact hδ z h z hz (z+a) hz' (by simpa using hd) (by rwa [dist_comm]) u hu
        · exact hδ (z+a) h z hz (z+a) hz' hd' (by simpa using hd) u hu
      linarith only [hvz, hc z hz]
  refine ⟨min δ η, lt_min hd hη, ?_⟩
  intro x hx y hy hxy
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [hle x hx y hy hxy, hle y hy x hx
    (show dist y x < min δ η by rwa [dist_comm]), hε]

end EndpointFN.Foundation

end
