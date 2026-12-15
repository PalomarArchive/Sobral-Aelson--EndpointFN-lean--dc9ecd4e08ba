module

public import EndpointFN.Foundation.PerronBasic
import EndpointFN.Foundation.PerronTest
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Translations of the Perron class

A shifted member need only be defined as a subsolution where both arguments
are in the open set. Subtracting a small constant lets us paste that member
onto a lower barrier. This proves continuity without assuming a comparison
principle for two nonsmooth viscosity solutions.
-/

public section

open Set Filter Metric
open scoped Topology Classical

namespace EndpointFN.Foundation

variable {n : ℕ} {F : Sym n → ℝ} {U : Set (Point n)}
  {u v φ : Point n → ℝ} {H : Sym n}

theorem has_hessian_translate {x : Point n} (hv : has_hessian v x H) (a : Point n) :
    has_hessian (fun y => v (y - a)) (x + a) H := by
  have he : fderiv ℝ (fun y => v (y - a)) = fun y => fderiv ℝ v (y - a) :=
    funext fun _ => fderiv_comp_sub a
  have ht : Tendsto (fun y => y - a) (𝓝 (x + a)) (𝓝 x) := by
    simpa using (continuousAt_id.tendsto.sub_const a : Tendsto (fun y => y - a) (𝓝 (x+a)) (𝓝 ((x+a)-a)))
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [ht.eventually hv.1] with y hy
    exact hy.comp y (differentiableAt_id.sub_const a)
  · rw [he]
    apply DifferentiableAt.comp (f := fun y => y - a)
    · simpa using hv.2.1
    · exact differentiableAt_id.sub_const a
  · intro i j
    rw [he, fderiv_comp_sub, add_sub_cancel_right]
    exact hv.2.2 i j

/-- Translating the argument and shifting vertically preserves the subsolution clause. -/
theorem ordinary_subsolution_translate (hu : ordinary_subsolution F U u) (a : Point n) (c : ℝ) :
    ordinary_subsolution F ((Homeomorph.addRight a) ⁻¹' U) (fun y => u (y + a) - c) := by
  let e := Homeomorph.addRight a
  refine ⟨hu.1.preimage e.continuous,
    (hu.2.1.comp e.continuous.continuousOn (mapsTo_preimage e U)).sub continuousOn_const, ?_⟩
  intro x hx v hv J hJ hm
  have hd : ContDiffAt ℝ 2 (fun y => v (y - a)) (x + a) := by
    apply ContDiffAt.comp (f := fun y => y - a)
    · simpa using hv
    · exact contDiffAt_id.sub contDiffAt_const
  apply hu.2.2 (x+a) hx _ (hd.add contDiffAt_const) _ (has_hessian_add_const
    (has_hessian_translate hJ a) c)
  have hloc := hm.isLocalMax ((hu.1.preimage e.continuous).mem_nhds hx)
  have ht : Tendsto (fun y => y - a) (𝓝 (x + a)) (𝓝 x) := by
    simpa using (continuousAt_id.tendsto.sub_const a : Tendsto (fun y => y - a) (𝓝 (x+a)) (𝓝 ((x+a)-a)))
  apply IsLocalMax.isLocalMaxOn
  filter_upwards [ht.eventually hloc] with y hy
  simp only [Pi.sub_apply, sub_add_cancel, add_sub_cancel_right] at hy ⊢
  linarith only [hy]

/-- Shift by a fixed small vector when one barrier works on the two boundary seams. -/
theorem perron_translate_le (hu : u ∈ perronClass F U φ) (hv : v ∈ perronClass F U φ)
    (a : Point n) (c : ℝ)
    (hs : ∀ x ∈ closure U, x + a ∈ closure U →
      (x ∈ frontier U ∨ x + a ∈ frontier U) → u (x+a) - c ≤ v x)
    {x : Point n} (hx : x ∈ closure U) (hy : x + a ∈ closure U)
    (hbd : BddAbove (Set.image (fun w => w x) (perronClass F U φ))) :
    u (x+a) - c ≤ perronEnvelope F U φ x := by
  let e := Homeomorph.addRight a
  let V := e ⁻¹' U
  let w := fun y => u (y+a) - c
  have hvc : ContinuousOn w (closure U ∩ closure V) := by
    have hs' : MapsTo e (closure U ∩ closure V) (closure U) := by
      intro z hz
      change z ∈ e ⁻¹' closure U
      rw [e.preimage_closure]
      exact hz.2
    exact (hu.2.1.comp e.continuous.continuousOn hs').sub continuousOn_const
  have hb : ∀ z ∈ closure U ∩ frontier V, w z ≤ v z := by
    intro z hz
    have h : z + a ∈ frontier U := by
      change z ∈ e ⁻¹' frontier U
      rw [e.preimage_frontier]
      exact hz.2
    exact hs z hz.1 (frontier_subset_closure h) (.inr h)
  by_cases h : x+a ∈ U
  · have hsub := restrict_ordinary_subsolution (ordinary_subsolution_translate hu.1 a c)
      (hv.1.1.inter (hu.1.1.preimage e.continuous)) inter_subset_right
    let g := V.piecewise (fun y => max (v y) (w y)) v
    have hg : g ∈ perronClass F U φ := by
      refine ⟨ordinary_subsolution_patch hv.1 hsub
          (hvc.mono (inter_subset_inter subset_closure Subset.rfl)) ?_,
        continuousOn_patch_max hv.2.1 hvc hb, ?_⟩
      · intro z hz
        exact hb z ⟨subset_closure hz.1, hz.2⟩
      · intro z hz
        unfold g
        by_cases hzV : z ∈ V
        · rw [piecewise_eq_of_mem _ _ _ hzV]
          exact max_le (hv.2.2 z hz)
            ((hs z (frontier_subset_closure hz) (subset_closure (show z+a ∈ U from hzV))
              (.inl hz)).trans (hv.2.2 z hz))
        · rw [piecewise_eq_of_notMem _ _ _ hzV]
          exact hv.2.2 z hz
    refine le_trans ?_ (le_perronEnvelope hg hbd)
    unfold g
    rw [piecewise_eq_of_mem _ _ _ (show x ∈ V from h)]
    exact le_max_right _ _
  · have hfr : x+a ∈ frontier U := ⟨hy, fun hi => h (interior_subset hi)⟩
    exact (hs x hx hy (.inr hfr)).trans (le_perronEnvelope hv hbd)

end EndpointFN.Foundation
end
