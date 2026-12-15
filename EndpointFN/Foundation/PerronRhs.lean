module

public import EndpointFN.Foundation.PerronRhsClass
import EndpointFN.Foundation.PerronTest
import Mathlib.Tactic.Linarith

/-! # Perron's interior equation with spatially varying source

A lower contact with operator value strictly above the source lets us raise a member
of the Perron class locally while preserving its boundary values. Applying this
to the continuous envelope gives the second viscosity inequality. Boundary
attainment is a separate issue from the interior equation.
-/

public section

open Set Metric Filter
open scoped Topology Classical

namespace EndpointFN.Foundation

variable {n : ℕ} {l L : ℝ} {G : Sym n → ℝ} {U : Set (Point n)}
  {u v φ g : Point n → ℝ} {x : Point n} {H : Sym n}

/-- A test violating the lower inequality gives a strictly higher admissible value
at the contact point. The new function agrees with the old one off the interior ball. -/
theorem exists_perron_rhs_lift (hG : elliptic l L G) (hl : 0 ≤ l)
    (hg : ContinuousOn g U) (hu : u ∈ perronClassRhs G U φ g)
    (hx : x ∈ U) (hv : ContDiffAt ℝ 2 v x) (hH : has_hessian v x H)
    (hm : IsLocalMinOn (u - v) U x) (hpos : g x < G H) :
    ∃ f ∈ perronClassRhs G U φ g, u x < f x := by
  have hU := hu.1.1
  obtain ⟨m, hgm, hmH⟩ := exists_between hpos
  have hsign : 0 < (1 : ℝ) * (G H - m) := by rw [one_mul]; exact sub_pos.mpr hmH
  obtain ⟨c, hcp, w, hw, hp⟩ := exists_strict_test_perturbation
    (G := fun K => G K - m) (hG.1.sub continuous_const) hv hH hsign
  have hwloc : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 w y ∧
      ∃ K : Sym n, has_hessian w y K ∧ g y < G K := by
    filter_upwards [hp, (hg.continuousAt (hU.mem_nhds hx)).eventually (gt_mem_nhds hgm)]
      with y hy hyg
    obtain ⟨hd, K, hK, hKp⟩ := hy
    rw [one_mul] at hKp
    exact ⟨hd, K, hK, lt_trans hyg (sub_pos.mp hKp)⟩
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
  have hsub : ordinary_subsolution_rhs G (U ∩ ball x r) z g := by
    apply ordinary_subsolution_rhs_of_has_hessian hG hl (hU.inter isOpen_ball)
    intro y hy
    obtain ⟨K, hK, hstrict⟩ := (hb (ball_subset_closedBall hy.2)).2.2.2
    exact ⟨K, has_hessian_add_const hK d, hstrict.le⟩
  have hcont {S : Set (Point n)} : ContinuousOn z (S ∩ closure (ball x r)) := by
    rw [closure_ball x hr.ne']
    exact hzc.mono inter_subset_right
  let f := (ball x r).piecewise (fun y => max (u y) (z y)) u
  refine ⟨f, ⟨ordinary_subsolution_rhs_patch hu.1 hsub hcont (fun y hy => hzb y hy.2),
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

/-- Continuity of the bounded Perron envelope implies both viscosity inequalities. -/
theorem ordinary_perron_rhs (hG : elliptic l L G) (hl : 0 ≤ l) (hg : ContinuousOn g U)
    (hne : (perronClassRhs G U φ g).Nonempty)
    (hbd : ∀ x ∈ U, BddAbove (Set.image (fun u => u x) (perronClassRhs G U φ g)))
    (hc : ContinuousOn (perronEnvelopeRhs G U φ g) (closure U)) :
    ordinary_subsolution_rhs G U (perronEnvelopeRhs G U φ g) g ∧
      ordinary_supersolution_rhs G U (perronEnvelopeRhs G U φ g) g := by
  have hu := perronEnvelopeRhs_mem hG.1 hg hne hbd hc
  refine ⟨hu.1, hu.1.1, hu.1.2.1, ?_⟩
  intro y hy v hv K hK hm
  by_contra! hpos
  obtain ⟨f, hf, hlt⟩ := exists_perron_rhs_lift hG hl hg hu hy hv hK hm hpos
  exact hlt.not_ge (le_perronEnvelopeRhs hf (hbd y hy))

end EndpointFN.Foundation

end
