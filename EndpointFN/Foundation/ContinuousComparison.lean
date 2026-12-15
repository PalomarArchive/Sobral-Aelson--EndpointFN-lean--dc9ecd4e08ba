module

public import EndpointFN.Foundation.LpSubsolution
public import EndpointFN.Foundation.PerronRhsBasic
import EndpointFN.Foundation.Viscosity
import EndpointFN.Foundation.SmoothTest
import EndpointFN.Foundation.Maximum
import EndpointFN.Foundation.RhsOrder
import EndpointFN.Foundation.Pucci

/-! # Comparing rough data through a continuous intermediate source -/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace EndpointFN.Foundation

variable {n : ℕ} {l L p : ℝ} {F : Sym n → ℝ} {V U : Set (Point n)}
    {u v f g : Point n → ℝ} {H : Point n → Sym n}

theorem ordinary_rhs_sub_barrier (hF : elliptic l L F) (hu : lp_subsolution p F U u f)
    (hVU : V ⊆ U) (hv : sobolev_test p V v H)
    (hg : ContinuousOn g V)
    (hb : ∀ᵐ y ∂volume.restrict V, pucci L l (H y) ≤ f y - g y) :
    ordinary_subsolution_rhs F V (u-v) g := by
  refine ⟨hv.2.1, (hu.2.2.1.mono hVU).sub hv.2.2.1, ?_⟩
  intro x hx w hw J hJ hm
  by_contra! hneg
  obtain ⟨Y,hY,hYV,hxY,K,hK,hxK,_,ht⟩ :=
    exists_sobolev_test_of_contDiffAt hu.1 hv.2.1 hx hw hJ
  have hFK : ContinuousAt (fun y => g y - F (K y)) x :=
    (hg.continuousAt (hv.2.1.mem_nhds hx)).sub
      (hF.1.continuousAt.comp ((hK x hxY).continuousAt (hY.mem_nhds hxY)))
  subst J
  obtain ⟨ε, hε, hsmall⟩ := exists_between (sub_pos.mpr hneg)
  have hnb : ∀ᶠ y in 𝓝 x, y ∈ Y ∧ ε < g y - F (K y) :=
    (hY.eventually_mem hxY).and (hFK.eventually (lt_mem_nhds hsmall))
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

theorem ordinary_rhs_add_barrier (hF : elliptic l L F) (hu : lp_solution p F U u f)
    (hVU : V ⊆ U) (hv : sobolev_test p V v H) (hg : ContinuousOn g V)
    (hb : ∀ᵐ y ∂volume.restrict V, pucci L l (H y) ≤ g y - f y) :
    ordinary_supersolution_rhs F V (u+v) g := by
  have hd : elliptic l L (fun X => -F (-X)) := by
    refine ⟨(hF.1.comp continuous_id.neg).neg,?_⟩
    intro X Y
    have h := hF.2 (-Y) (-X)
    simpa only [neg_sub_neg] using h
  apply ordinary_supersolution_rhs_dual
  rw [neg_add,← sub_eq_add_neg]
  apply ordinary_rhs_sub_barrier hd (lp_subsolution_neg_of_solution hu) hVU hv hg.neg
  filter_upwards [hb] with y hy
  simpa only [Pi.neg_apply,neg_sub_neg]

end EndpointFN.Foundation
end
