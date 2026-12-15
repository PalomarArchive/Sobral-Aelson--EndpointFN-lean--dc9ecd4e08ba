module

public import EndpointFN.Foundation.PerronSup
import EndpointFN.Foundation.PerronTest
import Mathlib.Tactic.Linarith

/-! # Perron's interior equation

A lower contact with a strictly positive operator value lets us raise a member
of the Perron class locally while preserving its boundary values. Applying this
to the continuous envelope gives the second viscosity inequality. Boundary
attainment is a separate issue from the interior equation.
-/

public section

open Set Metric Filter
open scoped Topology Classical

namespace EndpointFN.Foundation

variable {n : ℕ} {l L : ℝ} {G : Sym n → ℝ} {U : Set (Point n)}
  {u v φ : Point n → ℝ} {x : Point n} {H : Sym n}

/-- A test violating the lower inequality gives a strictly higher admissible value
at the contact point. The new function agrees with the old one off the interior ball. -/
theorem exists_perron_lift (hG : elliptic l L G) (hl : 0 ≤ l) (hu : u ∈ perronClass G U φ)
    (hx : x ∈ U) (hv : ContDiffAt ℝ 2 v x) (hH : has_hessian v x H)
    (hm : IsLocalMinOn (u - v) U x) (hpos : 0 < G H) :
    ∃ f ∈ perronClass G U φ, u x < f x := by
  have hU := hu.1.1
  have hsign : 0 < (1 : ℝ) * G H := by rwa [one_mul]
  obtain ⟨c, hcp, w, hw, hwloc⟩ := exists_strict_test_perturbation hG.1 hv hH hsign
  have hmin : ∀ᶠ y in 𝓝 x, u x - v x ≤ u y - v y := hm.isLocalMin (hU.mem_nhds hx)
  obtain ⟨r, hr, hb⟩ := nhds_basis_closedBall.eventually_iff.mp
    ((hU.eventually_mem hx).and (hmin.and hwloc))
  have hBU : closedBall x r ⊆ U := fun _ hy => (hb hy).1
  let d := u x - v x + c * r ^ 2
  let z : Point n → ℝ := fun y => w y + d
  have hzc : ContinuousOn z (closedBall x r) := by
    have hwc : ContinuousOn w (closedBall x r) :=
      fun _ hy => (hb hy).2.2.1.continuousAt.continuousWithinAt
    exact hwc.add continuousOn_const
  have hzb : ∀ y ∈ frontier (ball x r), z y ≤ u y := by
    rw [frontier_ball x hr.ne']
    intro y hy
    have hyr := mem_sphere.mp hy
    have hymin := (hb (mem_closedBall.mpr hyr.le)).2.1
    dsimp only [z, d]
    rw [hw, hyr, one_mul]
    linarith only [hymin]
  have hsub : ordinary_subsolution G (U ∩ ball x r) z := by
    apply ordinary_subsolution_of_has_hessian hG hl (hU.inter isOpen_ball)
    intro y hy
    obtain ⟨K, hK, hstrict⟩ := (hb (ball_subset_closedBall hy.2)).2.2.2
    rw [one_mul] at hstrict
    exact ⟨K, has_hessian_add_const hK d, hstrict.le⟩
  have hcont {S : Set (Point n)} : ContinuousOn z (S ∩ closure (ball x r)) := by
    rw [closure_ball x hr.ne']
    exact hzc.mono inter_subset_right
  let f := (ball x r).piecewise (fun y => max (u y) (z y)) u
  refine ⟨f, ⟨ordinary_subsolution_patch hu.1 hsub hcont (fun y hy => hzb y hy.2),
    continuousOn_patch_max hu.2.1 hcont (fun y hy => hzb y hy.2), ?_⟩, ?_⟩
  · intro y hy
    have hyU : y ∉ U := (hU.frontier_eq ▸ hy : y ∈ closure U \ U).2
    have hyb : y ∉ ball x r := fun h => hyU (hBU (ball_subset_closedBall h))
    dsimp only [f]
    rw [Set.piecewise_eq_of_notMem _ _ _ hyb]
    exact hu.2.2 y hy
  · dsimp only [f]
    rw [Set.piecewise_eq_of_mem _ _ _ (mem_ball_self hr)]
    apply lt_of_lt_of_le _ (le_max_right _ _)
    dsimp only [z, d]
    rw [hw, dist_self]
    linarith only [mul_pos hcp (sq_pos_of_pos hr)]

/-- For an elliptic operator the continuous, pointwise bounded Perron envelope
solves the ordinary homogeneous equation throughout the open domain. -/
theorem homogeneous_solution_perron (hG : elliptic l L G) (hl : 0 ≤ l)
    (hne : (perronClass G U φ).Nonempty)
    (hbd : ∀ x ∈ U, BddAbove (Set.image (fun u => u x) (perronClass G U φ)))
    (hc : ContinuousOn (perronEnvelope G U φ) (closure U)) :
    homogeneous_solution G U (perronEnvelope G U φ) := by
  have hu := perronEnvelope_mem hG.1 hne hbd hc
  refine ⟨hu.1.1, hu.1.2.1, ?_⟩
  intro y hy v hv K hK
  refine ⟨hu.1.2.2 y hy v hv K hK, fun hm => ?_⟩
  by_contra! hpos
  obtain ⟨f, hf, hlt⟩ := exists_perron_lift hG hl hu hy hv hK hm hpos
  exact hlt.not_ge (le_perronEnvelope hf (hbd y hy))

end EndpointFN.Foundation

end
