module

public import EndpointFN.Foundation.PucciSimilarity
import EndpointFN.Foundation.PerronSup
import EndpointFN.Foundation.PucciFamily
import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith

/-! # Averaging subsolutions for the minimal Pucci operator

On a compact set containing the domain, take the closed convex hull of continuous
representatives with the test inequality. Closure in the uniform norm preserves the
inequality by the Perron supremum theorem, after subtracting the approximation error.
-/

public section

open MeasureTheory Metric Set Filter

namespace EndpointFN.Foundation

variable {n : ℕ} {l L : ℝ} {K U : Set (Point n)} {u : Point n → ℝ}

private theorem scaled_pucci_min_subsolution (hu : ordinary_subsolution (pucci l L) U u)
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ordinary_subsolution (pucci l L) U (fun x => a * u x + b) := by
  have hm : MapsTo (fun y => (0 : Point n) + (1 : ℝ) • y) U U := by
    intro y hy
    simpa using hy
  simpa only [one_smul, zero_add] using
    ordinary_subsolution_pucci_similarity L l u U U 0 1 a b hu hu.1 one_pos ha hm

private theorem subsolution_of_uniform_approximation (hl : 0 < l) (hlL : l ≤ L)
    (hu : ContinuousOn u U)
    (happ : ∀ ε : ℝ, 0 < ε → ∃ v, ordinary_subsolution (pucci l L) U v ∧
      ∀ x ∈ U, |u x - v x| < ε) :
    ordinary_subsolution (pucci l L) U u := by
  let S := {v | ordinary_subsolution (pucci l L) U v ∧ ∀ x ∈ U, v x ≤ u x}
  have hnear (ε : ℝ) (hε : 0 < ε) : ∃ v ∈ S, ∀ x ∈ U, u x ≤ v x + ε := by
    obtain ⟨v, hv, he⟩ := happ _ (half_pos hε)
    have hw := scaled_pucci_min_subsolution hv one_pos (-(ε/2))
    simp only [one_mul] at hw
    refine ⟨_, ⟨hw, ?_⟩, ?_⟩
    · intro x hx
      linarith only [(abs_lt.mp (he x hx)).1]
    · intro x hx
      linarith only [(abs_lt.mp (he x hx)).2]
  obtain ⟨v, hv, _⟩ := hnear 1 one_pos
  have hbd (x) (hx : x ∈ U) : BddAbove (Set.image (fun w => w x) S) := by
    refine ⟨u x, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hw.2 x hx
  have hne : S.Nonempty := ⟨v, hv⟩
  apply ordinary_subsolution_sSup (in_family_pucci_min hl hlL).1.1 hne
    (fun _ hw => hw.1) hbd hu
  intro x hx
  refine le_antisymm ?_ (csSup_le (hne.image _) ?_)
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨w, hw, he⟩ := hnear ε hε
    exact (he x hx).trans (add_le_add_left (le_csSup (hbd x hx) ⟨w, hw, rfl⟩) _)
  · rintro _ ⟨w, hw, rfl⟩
    exact hw.2 x hx

/-- A probability average of translates, or of any other family with continuous
representatives on the same compact set, retains the upper test inequality. -/
theorem ordinary_subsolution_pucci_min_average (hl : 0 < l) (hlL : l ≤ L)
    (hadd : ∀ v w, ordinary_subsolution (pucci l L) U v →
      ordinary_subsolution (pucci l L) U w → ordinary_subsolution (pucci l L) U (v+w))
    [CompactSpace K] (hUK : U ⊆ K) {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {T : α → C(K, ℝ)} (hT : Integrable T μ)
    (hs : ∀ᵐ z ∂μ, ∃ v, ordinary_subsolution (pucci l L) U v ∧
      ∀ x : K, (x : Point n) ∈ U → T z x = v x)
    (hu : ContinuousOn u U) (he : ∀ x : K, (x : Point n) ∈ U → u x = ∫ z, T z x ∂μ) :
    ordinary_subsolution (pucci l L) U u := by
  let S : Set C(K, ℝ) := {w | ∃ v, ordinary_subsolution (pucci l L) U v ∧
    ∀ x : K, (x : Point n) ∈ U → w x = v x}
  have hcv : Convex ℝ S := by
    intro f hf g hg a b ha hb hab
    rcases ha.eq_or_lt with ha | ha
    · have hb' : b = 1 := by linarith only [ha, hab]
      simpa only [← ha, hb', zero_smul, zero_add, one_smul]
    rcases hb.eq_or_lt with hb | hb
    · have ha' : a = 1 := by linarith only [hb, hab]
      simpa only [← hb, ha', zero_smul, add_zero, one_smul]
    obtain ⟨v, hv, hev⟩ := hf
    obtain ⟨w, hw, hew⟩ := hg
    refine ⟨_, hadd _ _ (scaled_pucci_min_subsolution hv ha 0)
      (scaled_pucci_min_subsolution hw hb 0), ?_⟩
    intro x hx
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
      Pi.add_apply, hev x hx, hew x hx, add_zero]
  have hcl : (∫ z, T z ∂μ) ∈ closure S :=
    hcv.closure.integral_mem isClosed_closure (hs.mono fun _ hz => subset_closure hz) hT
  apply subsolution_of_uniform_approximation hl hlL hu
  intro ε hε
  obtain ⟨f, ⟨v, hv, hf⟩, hdist⟩ := Metric.mem_closure_iff.mp hcl ε hε
  refine ⟨v, hv, fun y hy => ?_⟩
  let x : K := ⟨y, hUK hy⟩
  have hd := (ContinuousMap.dist_apply_le_dist x).trans_lt hdist
  rw [ContinuousMap.integral_apply hT, ← he x hy, hf x hy, Real.dist_eq] at hd
  exact hd

end EndpointFN.Foundation

end
