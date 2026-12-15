module

public import EndpointFN.Frozen.LpSolution
public import EndpointFN.Frozen.HomogeneousSolution
import EndpointFN.Foundation.SmoothTest
import EndpointFN.Foundation.Viscosity

/-! # Smooth tests for the equation with a datum
At any point of continuity of the datum, a sign violation persists on a
neighborhood and supplies a forbidden strict Sobolev barrier.
-/

public section
open Set MeasureTheory Filter
open scoped Topology

namespace EndpointFN.Foundation

variable {n : ℕ} {p : ℝ} {F : Sym n → ℝ} {U : Set (Point n)}
  {u f v : Point n → ℝ} {x : Point n} {H : Sym n}

/-- At a continuity point the strict neighborhood formulation gives both
ordinary viscosity signs for a given classical test. -/
theorem smooth_contact_signs (hF : Continuous F) (hu : lp_solution p F U u f)
    (hx : x ∈ U) (hf : ContinuousAt f x) (hv : ContDiffAt ℝ 2 v x)
    (hH : has_hessian v x H) :
    (IsLocalMaxOn (u - v) U x → f x ≤ F H) ∧
    (IsLocalMinOn (u - v) U x → F H ≤ f x) := by
  obtain ⟨V,hV,hVU,hxV,K,hK,hxK,_,ht⟩ :=
    exists_sobolev_test_of_contDiffAt hu.1 hu.2.1 hx hv hH
  have hK' := (hK x hxV).continuousAt (hV.mem_nhds hxV)
  have hFK : ContinuousAt (fun y => F (K y)) x := hF.continuousAt.comp hK'
  subst H
  constructor
  · intro hm
    by_contra! hbad
    obtain ⟨ε,hε,hε'⟩ := exists_between (sub_pos.mpr hbad)
    have hnb : ∀ᶠ y in 𝓝 x, y ∈ V ∧ ε < f y - F (K y) :=
      (hV.eventually_mem hxV).and ((hf.sub hFK).eventually (lt_mem_nhds hε'))
    obtain ⟨W,hW,ho,hxW⟩ := eventually_nhds_iff.mp hnb
    have hWV : W ⊆ V := fun y hy => (hW y hy).1
    have hs := hu.2.2.2 W ho (hWV.trans hVU) v K (restrict_sobolev_test ht ho hWV) ε hε
    apply hs.1 _ x hxW (hm.mono (hWV.trans hVU))
    exact ae_restrict_of_forall_mem ho.measurableSet
      (fun y hy => le_sub_comm.mp (hW y hy).2.le)
  · intro hm
    by_contra! hbad
    obtain ⟨ε,hε,hε'⟩ := exists_between (sub_pos.mpr hbad)
    have hnb : ∀ᶠ y in 𝓝 x, y ∈ V ∧ ε < F (K y) - f y :=
      (hV.eventually_mem hxV).and ((hFK.sub hf).eventually (lt_mem_nhds hε'))
    obtain ⟨W,hW,ho,hxW⟩ := eventually_nhds_iff.mp hnb
    have hWV : W ⊆ V := fun y hy => (hW y hy).1
    have hs := hu.2.2.2 W ho (hWV.trans hVU) v K (restrict_sobolev_test ht ho hWV) ε hε
    apply hs.2 _ x hxW (hm.mono (hWV.trans hVU))
    exact ae_restrict_of_forall_mem ho.measurableSet
      (fun y hy => le_sub_iff_add_le'.mp (hW y hy).2.le)

/-- The implication from Lᵖ viscosity to ordinary viscosity at zero datum. -/
theorem homogeneous_of_lp_zero (hF : Continuous F)
    (hu : lp_solution p F U u (fun _ => 0)) : homogeneous_solution F U u :=
  ⟨hu.2.1, hu.2.2.1, fun _ hx _ hv _ hH =>
    smooth_contact_signs hF hu hx continuousAt_const hv hH⟩

end EndpointFN.Foundation

end
