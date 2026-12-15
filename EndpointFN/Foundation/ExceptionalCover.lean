module

public import EndpointFN.Foundation.MaximalCover
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Local density controls the exceptional part of a larger contact set

A nearest point of the smaller contact set centers the local estimate.
For a point at distance d, an inward shift retains a ball of radius d/8
inside the unit ball. Disjointness of these smaller balls permits summing
the estimates on the balls of radius 2d.
-/

public section

open Set MeasureTheory Metric
open scoped ENNReal

namespace EndpointFN.Foundation

variable {n : ℕ} {G H Z K : Set (Point n)} {ε : ℝ}

private theorem inward_distance_ball {x : Point n} (hx : x ∈ ball 0 1)
    {d : ℝ} (hd : 0 < d) (hd2 : d ≤ 2) (he : d = infDist x G) :
    ball ((1 - d / 8) • x) (d / 8) ⊆ ball x (d / 4) ∩ (ball 0 1 \ G) := by
  have hx1 := (mem_ball_zero_iff.mp hx).le
  have hs : dist ((1 - d / 8) • x) x ≤ d / 8 := by
    rw [dist_eq_norm, sub_smul, one_smul, sub_right_comm, sub_self, zero_sub,
      norm_neg, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ d / 8)]
    exact mul_le_of_le_one_right (by positivity) hx1
  have hsmall : ball ((1 - d / 8) • x) (d / 8) ⊆ ball x (d / 4) :=
    ball_subset_ball' (by linarith only [hs])
  have hunit : ball ((1 - d / 8) • x) (d / 8) ⊆ ball 0 1 := by
    apply ball_subset_ball'
    have hp : 0 ≤ 1 - d / 8 := by linarith only [hd2]
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hp]
    linarith only [mul_le_of_le_one_right hp hx1]
  intro y hy
  refine ⟨hsmall hy, hunit hy, ?_⟩
  intro hyG
  have hxy := mem_ball.mp (hsmall hy)
  rw [dist_comm] at hxy
  exact (lt_of_lt_of_le hxy (show d / 4 ≤ d by linarith only [hd])).not_ge
    (he.trans_le (infDist_le_dist_of_mem hyG))

private theorem compact_exceptional_cover (hG : IsCompact G) (hne : G.Nonempty)
    (hsub : G ⊆ closedBall 0 1) (hmono : G ⊆ H) (hε : 0 ≤ ε)
    (hloc : ∀ y ∈ G, ∀ r : ℝ, 0 < r → r ≤ 4 → (∃ z ∈ ball y r, z ∉ Z) →
      volume.real ((ball 0 1 \ H) ∩ closedBall y r) ≤ ε * volume.real (ball y r))
    (hK : IsCompact K) (hs : K ⊆ (ball 0 1 \ H) \ Z) :
    volume.real K ≤ 16 ^ n * ε * volume.real (ball 0 1 \ G) := by
  let d (x : Point n) := infDist x G
  choose y hy hdist using fun x => hG.exists_infDist_eq_dist hne x
  have hd (x : Point n) (hx : x ∈ K) : 0 < d x :=
    (hG.isClosed.notMem_iff_infDist_pos hne).mp (fun h => (hs hx).1.2 (hmono h))
  have hd2 (x : Point n) (hx : x ∈ K) : d x ≤ 2 := by
    rw [show d x = dist x (y x) from hdist x, dist_eq_norm]
    exact (norm_sub_le x (y x)).trans (by
      linarith only [mem_ball_zero_iff.mp (hs hx).1.1, mem_closedBall_zero_iff.mp (hsub (hy x))])
  have hc : K ⊆ ⋃ i ∈ K, ball i (d i / 4) :=
    fun x hx => mem_iUnion₂.mpr ⟨x, hx, mem_ball_self (div_pos (hd x hx) (by norm_num))⟩
  obtain ⟨I, hI, hdis, hcov⟩ :=
    compact_ball_selection (x := id) (ρ := fun i => d i / 4) hK hc
  let S (x : Point n) := ball ((1 - d x / 8) • x) (d x / 8)
  let T (x : Point n) := (ball 0 1 \ H) ∩ closedBall (y x) (2 * d x)
  have hS (x : Point n) (hx : x ∈ I) : S x ⊆ ball x (d x / 4) ∩ (ball 0 1 \ G) :=
    inward_distance_ball (hs (hI hx)).1.1 (hd x (hI hx)) (hd2 x (hI hx)) rfl
  have hdisS : (↑I : Set (Point n)).PairwiseDisjoint S :=
    hdis.mono_on (fun x hx => (hS x hx).trans inter_subset_left)
  have hsum : ∑ x ∈ I, volume.real (S x) ≤ volume.real (ball 0 1 \ G) := by
    rw [← measureReal_biUnion_finset hdisS (fun _ _ => measurableSet_ball)
      (fun _ _ => measure_ball_lt_top.ne)]
    exact measureReal_mono (iUnion₂_subset fun x hx => (hS x hx).trans inter_subset_right)
      ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne
  have hcovT : K ⊆ ⋃ x ∈ I, T x := by
    intro z hz
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp (hcov hz)
    apply mem_iUnion₂.mpr
    refine ⟨x, hx, (hs hz).1, ?_⟩
    have hxy : d x = dist x (y x) := hdist x
    have hle : 7 / 2 * (d x / 4) + dist x (y x) ≤ 2 * d x := by
      linarith only [hxy, hd x (hI hx)]
    exact ball_subset_closedBall (ball_subset_ball' hle hzx)
  have hfin : volume (⋃ x ∈ I, T x) ≠ ∞ :=
    (measure_mono (iUnion₂_subset fun _ _ => inter_subset_left.trans sdiff_subset)).trans_lt
      measure_ball_lt_top |>.ne
  refine ((measureReal_mono hcovT hfin).trans (measureReal_biUnion_finset_le I T)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (mul_nonneg (by positivity) hε))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hx
  have hdx := hd x (hI hx)
  have hxy : d x = dist x (y x) := hdist x
  have hr : 0 < 2 * d x := by positivity
  have hl := hloc (y x) (hy x) (2 * d x) hr (by linarith only [hd2 x (hI hx)])
    ⟨x, mem_ball.mpr (by linarith only [hdx, hxy]), (hs (hI hx)).2⟩
  refine hl.trans_eq ?_
  unfold S
  rw [real_volume_ball _ hr, real_volume_ball _ (show 0 < d x / 8 by positivity),
    show 2 * d x = 16 * (d x / 8) by ring, mul_pow]
  ring

/-- The local estimate is needed only at centers in G and on balls
reaching outside Z. The resulting factor is independent of the sets. -/
theorem exceptional_volume_le_of_local_bound (hG : IsCompact G) (hne : G.Nonempty)
    (hsub : G ⊆ closedBall 0 1) (hH : IsCompact H) (hmono : G ⊆ H)
    (hZ : IsOpen Z) (hfin : volume Z ≠ ∞) (hε : 0 ≤ ε)
    (hloc : ∀ y ∈ G, ∀ r : ℝ, 0 < r → r ≤ 4 → (∃ z ∈ ball y r, z ∉ Z) →
      volume.real ((ball 0 1 \ H) ∩ closedBall y r) ≤ ε * volume.real (ball y r)) :
    volume.real (ball 0 1 \ H) ≤ 16 ^ n * ε * volume.real (ball 0 1 \ G) + volume.real Z := by
  let C := 16 ^ n * ε * volume.real (ball 0 1 \ G) + volume.real Z
  have hC : 0 ≤ C :=
    add_nonneg (mul_nonneg (mul_nonneg (by positivity) hε) measureReal_nonneg) measureReal_nonneg
  have h : volume (ball 0 1 \ H) ≤ ENNReal.ofReal C := by
    rw [(isOpen_ball.sdiff hH.isClosed).measure_eq_iSup_isCompact volume]
    refine iSup_le fun K => iSup_le fun hs => iSup_le fun hk => ?_
    have hdiff := compact_exceptional_cover hG hne hsub hmono hε hloc
      (hk.diff hZ) (sdiff_subset_sdiff hs Subset.rfl)
    have hu : K ⊆ (K \ Z) ∪ Z := fun x hx => or_iff_not_imp_right.mpr (fun h => ⟨hx,h⟩)
    have hku : volume ((K \ Z) ∪ Z) ≠ ∞ :=
      (measure_union_lt_top (hk.diff hZ).measure_lt_top hfin.lt_top).ne
    have hkC : volume.real K ≤ C := ((measureReal_mono hu hku).trans
      (measureReal_union_le _ _)).trans (add_le_add hdiff le_rfl)
    exact (ENNReal.ofReal_toReal hk.measure_ne_top).symm.le.trans (ENNReal.ofReal_le_ofReal hkC)
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal hC] at hle
  exact hle

end EndpointFN.Foundation

end
