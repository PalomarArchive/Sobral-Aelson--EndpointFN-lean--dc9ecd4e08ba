module

public import EndpointFN.Foundation.PerronRhsBasic
import EndpointFN.Foundation.PerronSup

/-! # The Perron class for a continuous right-hand side

A strict failure of an upper test leaves a gap between its operator value and
the source. A constant between these values remains below the source locally,
so the supremum theorem for a constant shift of the operator applies.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace EndpointFN.Foundation

variable {n : ℕ} {G : Sym n → ℝ} {U V : Set (Point n)}
  {u v w φ g : Point n → ℝ} {x : Point n}

/-- Subsolutions continuous up to the boundary and bounded above there by φ. -/
def perronClassRhs {n : ℕ} (G : Sym n → ℝ) (U : Set (Point n)) (φ g : Point n → ℝ) :
    Set (Point n → ℝ) :=
  {u | ordinary_subsolution_rhs G U u g ∧ ContinuousOn u (closure U) ∧
    ∀ x ∈ frontier U, u x ≤ φ x}

/-- The upper envelope of the class at each point. -/
def perronEnvelopeRhs {n : ℕ} (G : Sym n → ℝ) (U : Set (Point n)) (φ g : Point n → ℝ)
    (x : Point n) : ℝ :=
  sSup (Set.image (fun u => u x) (perronClassRhs G U φ g))

theorem le_perronEnvelopeRhs (hu : u ∈ perronClassRhs G U φ g)
    (hbd : BddAbove (Set.image (fun w => w x) (perronClassRhs G U φ g))) :
    u x ≤ perronEnvelopeRhs G U φ g x :=
  le_csSup hbd ⟨u, hu, rfl⟩

theorem perronEnvelopeRhs_le (hne : (perronClassRhs G U φ g).Nonempty) {a : ℝ}
    (h : ∀ u ∈ perronClassRhs G U φ g, u x ≤ a) : perronEnvelopeRhs G U φ g x ≤ a := by
  apply csSup_le (hne.image (fun u => u x))
  rintro _ ⟨u, hu, rfl⟩
  exact h u hu

/-- Upper tests transfer to any subsolution touching a function from below on a neighborhood. -/
theorem ordinary_subsolution_rhs_of_support (hU : IsOpen U) (hw : ContinuousOn w U)
    (hs : ∀ x ∈ U, ∃ V : Set (Point n), x ∈ V ∧ V ⊆ U ∧
      ∃ u, ordinary_subsolution_rhs G V u g ∧ u x = w x ∧ ∀ y ∈ V, u y ≤ w y) :
    ordinary_subsolution_rhs G U w g := by
  refine ⟨hU, hw, ?_⟩
  intro x hx v hv H hH hm
  obtain ⟨V, hxV, hVU, u, hu, he, hle⟩ := hs x hx
  apply hu.2.2 x hxV v hv H hH
  filter_upwards [self_mem_nhdsWithin, hm.mono hVU] with y hy hmax
  change u y - v y ≤ u x - v x
  rw [he]
  exact (sub_le_sub (hle y hy) (le_refl (v y))).trans hmax

theorem ordinary_subsolution_rhs_max (hu : ordinary_subsolution_rhs G U u g)
    (hv : ordinary_subsolution_rhs G U v g) :
    ordinary_subsolution_rhs G U (fun y => max (u y) (v y)) g := by
  apply ordinary_subsolution_rhs_of_support hu.1 (hu.2.1.sup hv.2.1)
  intro y hy
  rcases le_total (u y) (v y) with h | h
  · exact ⟨U, hy, Subset.rfl, v, hv, (max_eq_right h).symm, fun _ _ => le_max_right _ _⟩
  · exact ⟨U, hy, Subset.rfl, u, hu, (max_eq_left h).symm, fun _ _ => le_max_left _ _⟩

/-- Paste a subsolution into an overlap by a maximum, with the original values outside.
At a seam point the original subsolution remains a lower support. -/
theorem ordinary_subsolution_rhs_patch (hu : ordinary_subsolution_rhs G U u g)
    (hv : ordinary_subsolution_rhs G (U ∩ V) v g) (hvc : ContinuousOn v (U ∩ closure V))
    (hb : ∀ x ∈ U ∩ frontier V, v x ≤ u x) :
    ordinary_subsolution_rhs G U (V.piecewise (fun y => max (u y) (v y)) u) g := by
  apply ordinary_subsolution_rhs_of_support hu.1 (continuousOn_patch_max hu.2.1 hvc hb)
  intro y hy
  by_cases hyV : y ∈ V
  · have hm := ordinary_subsolution_rhs_max (restrict_ordinary_subsolution_rhs hu hv.1 inter_subset_left) hv
    refine ⟨U ∩ V, ⟨hy, hyV⟩, inter_subset_left, _, hm, ?_, fun z hz => ?_⟩
    · rw [Set.piecewise_eq_of_mem V _ _ hyV]
    · rw [Set.piecewise_eq_of_mem V _ _ hz.2]
  · refine ⟨U, hy, Subset.rfl, u, hu, ?_, fun z _ => ?_⟩
    · rw [Set.piecewise_eq_of_notMem V _ _ hyV]
    by_cases hz : z ∈ V
    · rw [Set.piecewise_eq_of_mem V _ _ hz]
      exact le_max_left _ _
    · rw [Set.piecewise_eq_of_notMem V _ _ hz]

/-- Stability of continuous pointwise suprema. No maximizer in the class is required. -/
theorem ordinary_subsolution_rhs_sSup (hG : Continuous G) (hg : ContinuousOn g U)
    {S : Set (Point n → ℝ)} (hne : S.Nonempty) (hS : ∀ u ∈ S, ordinary_subsolution_rhs G U u g)
    (hbd : ∀ x ∈ U, BddAbove (Set.image (fun u => u x) S))
    {f : Point n → ℝ} (hc : ContinuousOn f U)
    (he : ∀ x ∈ U, f x = sSup (Set.image (fun u => u x) S)) :
    ordinary_subsolution_rhs G U f g := by
  have hU := (hS hne.choose hne.choose_spec).1
  refine ⟨hU, hc, ?_⟩
  intro x hx v hv H hH hm
  by_contra! hneg
  obtain ⟨m, hHm, hmg⟩ := exists_between hneg
  have hlocal := (hg.continuousAt (hU.mem_nhds hx)).eventually (lt_mem_nhds hmg)
  obtain ⟨V, hV, ho, hxV⟩ := eventually_nhds_iff.mp ((hU.eventually_mem hx).and hlocal)
  have hVU : V ⊆ U := fun y hy => (hV y hy).1
  have hs (u) (hu : u ∈ S) : ordinary_subsolution (fun K => G K - m) V u :=
    ordinary_subsolution_shift_of_rhs (restrict_ordinary_subsolution_rhs (hS u hu) ho hVU)
      (fun y hy => (hV y hy).2.le)
  have hf := ordinary_subsolution_sSup (hG.sub continuous_const) hne hs
    (fun y hy => hbd y (hVU hy)) (hc.mono hVU) (fun y hy => he y (hVU hy))
  exact hHm.not_ge (sub_nonneg.mp (hf.2.2 x hxV v hv H hH (hm.mono hVU)))

theorem perronEnvelopeRhs_mem (hG : Continuous G) (hg : ContinuousOn g U)
    (hne : (perronClassRhs G U φ g).Nonempty)
    (hbd : ∀ x ∈ U, BddAbove (Set.image (fun u => u x) (perronClassRhs G U φ g)))
    (hc : ContinuousOn (perronEnvelopeRhs G U φ g) (closure U)) :
    perronEnvelopeRhs G U φ g ∈ perronClassRhs G U φ g :=
  ⟨ordinary_subsolution_rhs_sSup hG hg hne (fun _ hu => hu.1) hbd (hc.mono subset_closure)
      (fun _ _ => rfl), hc,
    fun x hx => perronEnvelopeRhs_le hne (fun _ hu => hu.2.2 x hx)⟩

end EndpointFN.Foundation

end
end
