module

public import EndpointFN.Foundation.PerronBasic
import EndpointFN.Foundation.PerronTest
import Mathlib.Tactic.Linarith

/-! # Stability of continuous suprema of subsolutions

A strict violation of an upper test persists after a quadratic perturbation.
A member sufficiently close to the supremum at the center then has an interior
maximum against that perturbed test. The member need not attain the supremum.
-/

public section

open Set Metric Filter
open scoped Topology

namespace EndpointFN.Foundation

variable {n : ℕ} {G : Sym n → ℝ} {U : Set (Point n)} {φ : Point n → ℝ}

/-- A continuous pointwise supremum of a nonempty locally admissible family
of subsolutions satisfies all upper-test inequalities. -/
theorem ordinary_subsolution_sSup (hG : Continuous G) {S : Set (Point n → ℝ)}
    (hne : S.Nonempty) (hS : ∀ u ∈ S, ordinary_subsolution G U u)
    (hbd : ∀ x ∈ U, BddAbove (Set.image (fun u => u x) S))
    {f : Point n → ℝ} (hc : ContinuousOn f U)
    (he : ∀ x ∈ U, f x = sSup (Set.image (fun u => u x) S)) :
    ordinary_subsolution G U f := by
  have hU := (hS hne.choose hne.choose_spec).1
  refine ⟨hU, hc, ?_⟩
  intro x hx v hv H hH hm
  by_contra! hneg
  have hsign : 0 < (-1 : ℝ) * G H := by simpa only [neg_one_mul, neg_pos]
  obtain ⟨c, hcp, w, hw, hwloc⟩ := exists_strict_test_perturbation hG hv hH hsign
  have hmax : ∀ᶠ y in 𝓝 x, f y - v y ≤ f x - v x := hm.isLocalMax (hU.mem_nhds hx)
  obtain ⟨r, hr, hb⟩ := nhds_basis_closedBall.eventually_iff.mp
    ((hU.eventually_mem hx).and (hmax.and hwloc))
  have hBU : closedBall x r ⊆ U := fun _ hy => (hb hy).1
  have gap : f x - c * r ^ 2 < sSup (Set.image (fun u => u x) S) := by
    rw [← he x hx]
    exact sub_lt_self _ (mul_pos hcp (sq_pos_of_pos hr))
  obtain ⟨_, ⟨u, hu, rfl⟩, huclose⟩ := exists_lt_of_lt_csSup (hne.image _) gap
  change f x - c * r ^ 2 < u x at huclose
  have hwc : ContinuousOn w (closedBall x r) :=
    fun _ hy => (hb hy).2.2.1.continuousAt.continuousWithinAt
  have hxc : x ∈ closedBall x r := mem_closedBall_self hr.le
  obtain ⟨y, hy, hbest⟩ := (isCompact_closedBall x r).exists_isMaxOn ⟨x, hxc⟩
    (((hS u hu).2.1.mono hBU).sub hwc)
  obtain ⟨hyU, hymax, hyw, K, hK, hstrict⟩ := hb hy
  have hyb : y ∈ ball x r := by
    by_contra hout
    have hyr := eq_of_le_of_not_lt (mem_closedBall.mp hy) (mt mem_ball.mpr hout)
    have hle : u y ≤ f y := by
      rw [he y hyU]
      exact le_csSup (hbd y hyU) ⟨u, hu, rfl⟩
    have hcmp : u x - w x ≤ u y - w y := hbest hxc
    rw [hw, hw, hyr, dist_self] at hcmp
    linarith only [hcmp, hle, hymax, huclose]
  have hlocal := hbest.isLocalMax
    (mem_of_superset (isOpen_ball.mem_nhds hyb) ball_subset_closedBall)
  have hnonneg := (hS u hu).2.2 y hyU w hyw K hK (hlocal.isLocalMaxOn U)
  exact (not_lt_of_ge hnonneg) (by simpa only [neg_one_mul, neg_pos] using hstrict)

/-- The Perron envelope is itself admissible once it is continuous on the closure.
Every member imposes the same boundary upper bound. -/
theorem perronEnvelope_mem (hG : Continuous G) (hne : (perronClass G U φ).Nonempty)
    (hbd : ∀ x ∈ U, BddAbove (Set.image (fun u => u x) (perronClass G U φ)))
    (hc : ContinuousOn (perronEnvelope G U φ) (closure U)) :
    perronEnvelope G U φ ∈ perronClass G U φ :=
  ⟨ordinary_subsolution_sSup hG hne (fun _ hu => hu.1) hbd (hc.mono subset_closure)
      (fun _ _ => rfl), hc,
    fun x hx => perronEnvelope_le hne (fun _ hu => hu.2.2 x hx)⟩

end EndpointFN.Foundation

end
