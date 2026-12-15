module

public import EndpointFN.Frozen.InteriorRadius
public import EndpointFN.Frozen.Inside
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith

/-! # Geometry of the interior radius for Corollaries 4.5 and 5.3

The frontier can be empty, and the set of centers need not itself be closed.
Separation is measured in the extended reals before truncation at one.
-/

public section

open Set Metric MeasureTheory
open scoped ENNReal

namespace EndpointFN.Endpoint

variable {n : ℕ} {K U : Set (Point n)}

/-- Compact containment separates all centers uniformly from the frontier. -/
theorem interiorRadius_pos (hU : IsOpen U) (hK : inside K U) : 0 < interiorRadius K U := by
  have hdis : Disjoint (closure K) (frontier U) :=
    (Set.disjoint_iff_inter_eq_empty.mpr hU.inter_frontier_eq).mono_left hK.2
  obtain ⟨δ, hδ, hd⟩ := exists_pos_forall_lt_edist hK.1 isClosed_frontier hdis
  have hpos : 0 < ⨅ y ∈ K, infEDist y (frontier U) :=
    (ENNReal.coe_pos.mpr hδ).trans_le (le_iInf₂ fun y hy =>
      le_infEDist.mpr fun z hz => (hd y (subset_closure hy) z hz).le)
  exact ENNReal.toReal_pos (lt_min one_pos (ENNReal.div_pos hpos.ne' (by norm_num))).ne'
    (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _))

/-- Convexity keeps the ball on the same side of the frontier as its center. -/
theorem ball_four_mul_interiorRadius_subset (hU : IsOpen U) (hK : inside K U)
    {y : Point n} (hy : y ∈ K) : ball y (4 * interiorRadius K U) ⊆ U := by
  have hr := interiorRadius_pos hU hK
  have he : ENNReal.ofReal (4 * interiorRadius K U) ≤ infEDist y (frontier U) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat]
    unfold interiorRadius
    refine (mul_le_mul_right (ENNReal.ofReal_toReal_le.trans (min_le_right _ _)) _).trans ?_
    exact ENNReal.mul_div_le.trans (iInf₂_le y hy)
  apply (convex_ball y _).isPreconnected.subset_of_closure_inter_subset hU
    ⟨y, mem_ball_self (by positivity), hK.2 (subset_closure hy)⟩
  rintro z ⟨hz, hzb⟩
  by_contra hn
  have hf : z ∈ frontier U := ⟨hz, fun h => hn (interior_subset h)⟩
  have hge := he.trans (infEDist_le_edist_of_mem hf)
  rw [edist_dist, dist_comm] at hge
  exact (not_lt_of_ge hge) ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hzb)

/-- The open set used for the two local norms has compact closure still inside U. -/
theorem inside_interior_balls (hU : IsOpen U) (hK : inside K U) :
    inside (⋃ y ∈ K, ball y (2 * interiorRadius K U)) U := by
  have hr := interiorRadius_pos hU hK
  rw [← thickening_eq_biUnion_ball]
  have hs := closure_thickening_subset_cthickening (2 * interiorRadius K U) K
  have hc : IsCompact (cthickening (2 * interiorRadius K U) K) := by
    rw [← cthickening_closure]
    exact hK.1.cthickening
  refine ⟨hc.of_isClosed_subset isClosed_closure hs, hs.trans ?_⟩
  refine (cthickening_subset_thickening' (show 0 < 4 * interiorRadius K U by positivity)
    (by linarith only [hr]) K).trans ?_
  rw [thickening_eq_biUnion_ball]
  exact iUnion₂_subset fun _ hy => ball_four_mul_interiorRadius_subset hU hK hy

/-- A continuous function is essentially bounded on an open, compactly contained set. -/
theorem memLp_top_inside {u : Point n → ℝ} (hu : ContinuousOn u U)
    (ho : IsOpen K) (hK : inside K U) : MemLp u ⊤ (volume.restrict K) := by
  obtain ⟨C, hC⟩ := hK.1.exists_bound_of_continuousOn (hu.mono hK.2)
  refine memLp_top_of_bound
    ((hu.mono (subset_closure.trans hK.2)).aestronglyMeasurable ho.measurableSet) C ?_
  filter_upwards [ae_restrict_mem ho.measurableSet] with y hy using hC y (subset_closure hy)

end EndpointFN.Endpoint

end
