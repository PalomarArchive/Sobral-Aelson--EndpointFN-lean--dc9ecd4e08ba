module

public import EndpointFN.Frozen.LpSolution
public import EndpointFN.Foundation.PerronBasic
import EndpointFN.Foundation.Viscosity
import EndpointFN.Foundation.SmoothTest
import EndpointFN.Foundation.SmoothABPDual
import EndpointFN.Foundation.Maximum

/-! # Upper Sobolev tests for Pucci comparison

The right hand side is evaluated only in the almost everywhere inequalities.
No continuity of the data or of their Hessian representatives is imposed.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace EndpointFN.Foundation

/-- The upper-contact half of the equation, with the increasing sign. -/
def lp_subsolution {n : ℕ} (p : ℝ) (F : Sym n → ℝ) (U : Set (Point n))
    (u f : Point n → ℝ) : Prop :=
  0 < p ∧ IsOpen U ∧ ContinuousOn u U ∧
  ∀ V : Set (Point n), IsOpen V → V ⊆ U →
    ∀ (v : Point n → ℝ) (H : Point n → Sym n), sobolev_test p V v H →
    ∀ ε : ℝ, 0 < ε → (∀ᵐ x ∂volume.restrict V, F (H x) ≤ f x - ε) →
      ∀ y ∈ V, ¬ IsLocalMaxOn (u - v) V y

variable {n : ℕ} {p l L : ℝ} {F : Sym n → ℝ} {U V : Set (Point n)}
  {u v f g : Point n → ℝ} {H : Point n → Sym n}

theorem lp_subsolution_of_solution (hu : lp_solution p F U u f) :
    lp_subsolution p F U u f :=
  ⟨hu.1, hu.2.1, hu.2.2.1,
    fun V hV hVU v H hv ε hε => (hu.2.2.2 V hV hVU v H hv ε hε).1⟩

theorem lp_subsolution_neg_of_solution (hu : lp_solution p F U u f) :
    lp_subsolution p (fun X => -F (-X)) U (-u) (-f) := by
  refine ⟨hu.1, hu.2.1, hu.2.2.1.neg, ?_⟩
  intro V hV hVU v H hv ε hε h x hx hm
  apply (hu.2.2.2 V hV hVU (-v) (-H) (sobolev_test_neg hv) ε hε).2 _ x hx
  · have he : (fun y => -((-u - v) y)) = u - -v := by
      funext y
      simp only [Pi.sub_apply, Pi.neg_apply, neg_sub, sub_neg_eq_add, add_comm]
    rw [← he]
    exact hm.neg
  filter_upwards [h] with z hz
  simp only [Pi.neg_apply] at hz ⊢
  linarith only [hz]

theorem lp_subsolution_of_le (hu : lp_subsolution p F U u f)
    (h : ∀ᵐ z ∂volume.restrict U, g z ≤ f z) :
    lp_subsolution p F U u g := by
  refine ⟨hu.1, hu.2.1, hu.2.2.1, ?_⟩
  intro V hV hVU v H hv ε hε hb
  apply hu.2.2.2 V hV hVU v H hv ε hε
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hVU h, hb] with z hz hz'
  exact hz'.trans (sub_le_sub_right hz ε)

/-- Subtract a strong Pucci barrier on a subdomain. A wrong smooth contact
there would give a strict Sobolev barrier for u on a smaller open neighborhood. -/
theorem ordinary_subsolution_sub_barrier (hF : elliptic l L F)
    (hu : lp_subsolution p F U u f) (hVU : V ⊆ U) (hv : sobolev_test p V v H)
    (hb : ∀ᵐ x ∂volume.restrict V, pucci L l (H x) ≤ f x) :
    ordinary_subsolution F V (u - v) := by
  refine ⟨hv.2.1, (hu.2.2.1.mono hVU).sub hv.2.2.1, ?_⟩
  intro x hx w hw J hJ hm
  by_contra! hneg
  obtain ⟨Y,hY,hYV,hxY,K,hK,hxK,_,ht⟩ :=
    exists_sobolev_test_of_contDiffAt hu.1 hv.2.1 hx hw hJ
  have hFK : ContinuousAt (fun y => F (K y)) x :=
    hF.1.continuousAt.comp ((hK x hxY).continuousAt (hY.mem_nhds hxY))
  subst J
  obtain ⟨ε, hε, hsmall⟩ := exists_between (neg_pos.mpr hneg)
  have hnb : ∀ᶠ y in 𝓝 x, y ∈ Y ∧ ε < -F (K y) :=
    (hY.eventually_mem hxY).and (hFK.neg.eventually (lt_mem_nhds hsmall))
  obtain ⟨Z,hZ,ho,hxZ⟩ := eventually_nhds_iff.mp hnb
  have hZY : Z ⊆ Y := fun y hy => (hZ y hy).1
  have hZV := hZY.trans hYV
  have hs := sobolev_test_add (restrict_sobolev_test hv ho hZV) (restrict_sobolev_test ht ho hZY)
  apply hu.2.2.2 Z ho (hZV.trans hVU) _ _ hs ε hε _ x hxZ
  · have he : (u - fun y => v y + w y) = u - v - w := by
      funext y
      simp only [Pi.sub_apply, sub_add_eq_sub_sub]
    rw [he]
    exact hm.mono hZV
  filter_upwards [ae_restrict_mem ho.measurableSet,
    ae_restrict_of_ae_restrict_of_subset hZV hb] with y hy hyb
  have h := (hF.2 (H y + K y) (K y)).2
  rw [add_sub_cancel_right] at h
  linarith only [h, hyb, (hZ y hy).2]

end EndpointFN.Foundation
end
