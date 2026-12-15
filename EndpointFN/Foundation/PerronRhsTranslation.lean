module

public import EndpointFN.Foundation.PerronRhsClass
import EndpointFN.Foundation.PerronTranslation
import EndpointFN.Foundation.PerronTest
import EndpointFN.Foundation.ClassicalContact
import EndpointFN.Foundation.Quadratic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Translation of subsolutions with a variable source

A translation changes the source by the same translation. A small positive
quadratic restores the original inequality on the overlap whenever the source
oscillation is within the ellipticity gain.
-/

public section

open Set Filter Metric
open scoped Topology Classical

namespace EndpointFN.Foundation

variable {n : ℕ} {l L : ℝ} {F : Sym n → ℝ} {U : Set (Point n)}
  {u v φ g f : Point n → ℝ}

/-- Translating the argument and shifting vertically translates the source. -/
theorem ordinary_subsolution_rhs_translate (hu : ordinary_subsolution_rhs F U u g) (a : Point n) (c : ℝ) :
    ordinary_subsolution_rhs F ((Homeomorph.addRight a) ⁻¹' U) (fun y => u (y + a) - c)
      (fun y => g (y + a)) := by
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

/-- A positive quadratic pays for an increase in the source. -/
theorem ordinary_subsolution_rhs_add_quadratic (hF : elliptic l L F)
    (hu : ordinary_subsolution_rhs F U u g) {t : ℝ} (ht : 0 ≤ t)
    (hfg : ∀ y ∈ U, f y ≤ g y + l * ((2*t) * n)) :
    ordinary_subsolution_rhs F U (fun y => u y + t * ‖y‖ ^ 2) f := by
  have hq : ContDiff ℝ 2 (fun y : Point n => t * ‖y‖ ^ 2) :=
    contDiff_const.mul (contDiff_id.norm_sq ℝ)
  refine ⟨hu.1, hu.2.1.add hq.continuous.continuousOn, ?_⟩
  intro y hy v hv H hH hm
  have hs := hu.2.2 y hy _ (hv.sub hq.contDiffAt) _
    (has_hessian_sub hH (has_hessian_quadratic t y))
  have he : u - (fun z => v z - t * ‖z‖ ^ 2) = (fun z => u z + t * ‖z‖ ^ 2) - v := by
    funext z
    simp only [Pi.sub_apply]
    ring
  rw [he] at hs
  have hshift := elliptic_shift_upper hF H (show 0 ≤ 2*t by positivity)
  linarith only [hfg y hy, hshift, hs hm]

/-- The translated function can be pasted against the barrier v when their
values are ordered on the two boundary seams. -/
theorem perron_rhs_translate_le (hF : elliptic l L F)
    (hu : u ∈ perronClassRhs F U φ g) (hv : v ∈ perronClassRhs F U φ g)
    (a : Point n) (c t : ℝ) (ht : 0 ≤ t)
    (hg : ∀ x ∈ U, x + a ∈ U → g x ≤ g (x+a) + l * ((2*t) * n))
    (hs : ∀ x ∈ closure U, x + a ∈ closure U →
      (x ∈ frontier U ∨ x + a ∈ frontier U) → u (x+a) - c + t * ‖x‖ ^ 2 ≤ v x)
    {x : Point n} (hx : x ∈ closure U) (hy : x + a ∈ closure U)
    (hbd : BddAbove (Set.image (fun w => w x) (perronClassRhs F U φ g))) :
    u (x+a) - c ≤ perronEnvelopeRhs F U φ g x := by
  let e := Homeomorph.addRight a
  let V := e ⁻¹' U
  let w := fun y => u (y+a) - c + t * ‖y‖ ^ 2
  apply le_trans (show u (x+a) - c ≤ w x from
    le_add_of_nonneg_right (mul_nonneg ht (sq_nonneg _)))
  have hvc : ContinuousOn w (closure U ∩ closure V) := by
    have hs' : MapsTo e (closure U ∩ closure V) (closure U) := by
      intro z hz
      change z ∈ e ⁻¹' closure U
      rw [e.preimage_closure]
      exact hz.2
    exact ((hu.2.1.comp e.continuous.continuousOn hs').sub continuousOn_const).add
      (continuousOn_const.mul (continuous_norm.continuousOn.pow 2))
  have hb : ∀ z ∈ closure U ∩ frontier V, w z ≤ v z := by
    intro z hz
    have h : z + a ∈ frontier U := by
      change z ∈ e ⁻¹' frontier U
      rw [e.preimage_frontier]
      exact hz.2
    exact hs z hz.1 (frontier_subset_closure h) (.inr h)
  by_cases h : x+a ∈ U
  · have hsub : ordinary_subsolution_rhs F (U ∩ V) w g := by
      apply ordinary_subsolution_rhs_add_quadratic hF
        (restrict_ordinary_subsolution_rhs (ordinary_subsolution_rhs_translate hu.1 a c)
          (hv.1.1.inter (hu.1.1.preimage e.continuous)) inter_subset_right) ht
      exact fun z hz => hg z hz.1 hz.2
    let p := V.piecewise (fun y => max (v y) (w y)) v
    have hp : p ∈ perronClassRhs F U φ g := by
      refine ⟨ordinary_subsolution_rhs_patch hv.1 hsub
          (hvc.mono (inter_subset_inter subset_closure Subset.rfl)) ?_,
        continuousOn_patch_max hv.2.1 hvc hb, ?_⟩
      · intro z hz
        exact hb z ⟨subset_closure hz.1, hz.2⟩
      · intro z hz
        unfold p
        by_cases hzV : z ∈ V
        · rw [piecewise_eq_of_mem _ _ _ hzV]
          exact max_le (hv.2.2 z hz)
            ((hs z (frontier_subset_closure hz) (subset_closure (show z+a ∈ U from hzV))
              (.inl hz)).trans (hv.2.2 z hz))
        · rw [piecewise_eq_of_notMem _ _ _ hzV]
          exact hv.2.2 z hz
    refine le_trans ?_ (le_perronEnvelopeRhs hp hbd)
    unfold p
    rw [piecewise_eq_of_mem _ _ _ (show x ∈ V from h)]
    exact le_max_right _ _
  · have hfr : x+a ∈ frontier U := ⟨hy, fun hi => h (interior_subset hi)⟩
    exact (hs x hx hy (.inr hfr)).trans (le_perronEnvelopeRhs hv hbd)

end EndpointFN.Foundation

end
