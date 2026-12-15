module

public import EndpointFN.Frozen.Point
import EndpointFN.Analysis.Gradient
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Upper affine contacts of a semiconvex function

Projecting the compact set of pairs of contact points and bounded slopes avoids
any continuity assumption on the chosen lower supporting slopes. On the interior
contacts the two slopes agree, and the quadratic lower bound gives Lipschitz control
of this common slope along the compact contact set.
-/

public section

open Set Filter Metric
open scoped RealInnerProductSpace Topology NNReal

namespace EndpointFN.Foundation

variable {n : ℕ} {x y z p q : Point n} {W : Point n → ℝ} {P : Point n → Point n}
  {r A b D δ B : ℝ} {K S : Set (Point n)}

/-- Test a quadratic lower support at `y` against an affine upper support at `z`.
The number `B` bounds the gap of the upper support at `y`. -/
private theorem contact_slope_gap (hA : 0 ≤ A) (hδ : 0 < δ) (hball : ball y δ ⊆ K)
    (hl : ∀ t ∈ K, W y + ⟪p, t - y⟫ - A * ‖t - y‖ ^ 2 ≤ W t)
    (hu : ∀ t ∈ K, W t ≤ W z + ⟪q, t - z⟫)
    (hgap : W z + ⟪q, y - z⟫ ≤ W y + B) :
    ‖p - q‖ * δ ≤ 2 * (B + A * δ ^ 2) := by
  have htest (v : Point n) (hv : ‖v‖ < δ) : ⟪p - q, v⟫ ≤ B + A * δ ^ 2 := by
    have ht : y + v ∈ K := hball (by rwa [mem_ball, dist_eq_norm, add_sub_cancel_left])
    have h := (hl _ ht).trans (hu _ ht)
    rw [add_sub_cancel_left, add_sub_right_comm y v z, inner_add_right] at h
    rw [inner_sub_left]
    have hs := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg v) hv.le 2) hA
    linarith only [h, hgap, hs]
  apply Analysis.norm_mul_radius_le_of_affine_bound (y := 0) 0 hδ
  intro t ht
  rw [mem_ball, dist_zero_right] at ht
  rw [zero_add, sub_zero]
  exact abs_le'.mpr ⟨htest t ht, by
    simpa only [inner_neg_right] using htest (-t) (by rwa [norm_neg])⟩

/-- A quadratic lower support and an affine upper support at an interior point
necessarily have the same slope. -/
theorem eq_of_lower_quadratic_upper_affine (hA : 0 ≤ A) (hy : K ∈ 𝓝 y)
    (hl : ∀ t ∈ K, W y + ⟪p, t - y⟫ - A * ‖t - y‖ ^ 2 ≤ W t)
    (hu : ∀ t ∈ K, W t ≤ W y + ⟪q, t - y⟫) : p = q := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hy
  have ht : Tendsto (fun d : ℝ => 2 * A * d) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using h.const_mul (2 * A)
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT hε] with d hd
  have hg := contact_slope_gap hA hd.1 ((ball_subset_ball hd.2.le).trans hball) hl hu
    (B := 0) (by rw [sub_self, inner_zero_right])
  apply le_of_mul_le_mul_right _ hd.1
  exact hg.trans_eq (by ring)

/-- The common slopes at interior contacts vary by at most `4A` times the distance,
provided the pair is closer than the available interior radius. -/
theorem dist_contact_slope_le (hA : 0 ≤ A) (hy : y ∈ K)
    (hball : ball y (dist y z) ⊆ K)
    (hly : ∀ t ∈ K, W y + ⟪P y, t - y⟫ - A * ‖t - y‖ ^ 2 ≤ W t)
    (hlz : ∀ t ∈ K, W z + ⟪P z, t - z⟫ - A * ‖t - z‖ ^ 2 ≤ W t)
    (huz : ∀ t ∈ K, W t ≤ W z + ⟪P z, t - z⟫) :
    dist (P y) (P z) ≤ 4 * A * dist y z := by
  rcases eq_or_ne y z with rfl | hne
  · rw [dist_self, dist_self, mul_zero]
  have hd := dist_pos.mpr hne
  have hgap : W z + ⟪P z, y - z⟫ ≤ W y + A * dist y z ^ 2 := by
    rw [dist_eq_norm]
    exact sub_le_iff_le_add.mp (hlz y hy)
  rw [dist_eq_norm (P y)]
  apply le_of_mul_le_mul_right _ hd
  exact (contact_slope_gap hA hd hball hly huz hgap).trans_eq (by ring)

/-- A compact set of interior contacts with bounded slopes carries a Lipschitz
restriction of the slope map, including for pairs farther apart than the margin. -/
theorem lipschitzOnWith_contact_slope (hA : 0 ≤ A)
    (hS : IsCompact S) (hsub : S ⊆ ball x r)
    (hl : ∀ y ∈ closedBall x r, ∀ t ∈ closedBall x r,
      W y + ⟪P y, t - y⟫ - A * ‖t - y‖ ^ 2 ≤ W t)
    (hu : ∀ y ∈ S, ∀ t ∈ closedBall x r, W t ≤ W y + ⟪P y, t - y⟫)
    (hp : ∀ y ∈ S, ‖P y‖ ≤ D) : ∃ L : ℝ≥0, LipschitzOnWith L P S := by
  obtain ⟨δ, hδ, hthick⟩ := hS.exists_thickening_subset_open isOpen_ball hsub
  have hK := hsub.trans ball_subset_closedBall
  refine ⟨⟨max (4 * A) (2 * D / δ), by positivity⟩, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro y hy z hz
  rcases le_total (dist y z) δ with hd | hd
  · have hball : ball y (dist y z) ⊆ closedBall x r :=
      (ball_subset_ball hd).trans ((ball_subset_thickening hy δ).trans
        (hthick.trans ball_subset_closedBall))
    exact (dist_contact_slope_le hA (hK hy) hball (hl y (hK hy)) (hl z (hK hz))
      (hu z hz)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  calc
    dist (P y) (P z) ≤ ‖P y‖ + ‖P z‖ := by rw [dist_eq_norm]; exact norm_sub_le _ _
    _ ≤ 2 * D := (add_le_add (hp y hy) (hp z hz)).trans_eq (two_mul D).symm
    _ = 2 * D / δ * δ := (div_mul_cancel₀ _ hδ.ne').symm
    _ ≤ max (4 * A) (2 * D / δ) * dist y z :=
      mul_le_mul (le_max_right _ _) hd hδ.le (by positivity)

/-- Compactness concerns pairs of contact points and slopes. The prescribed map `P`
is absent from this argument. -/
private theorem isCompact_upper_contact_pairs (hc : ContinuousOn W (closedBall x r)) (D : ℝ) :
    IsCompact {a : Point n × Point n | a.1 ∈ closedBall x r ∧ a.2 ∈ closedBall 0 D ∧
      ∀ z ∈ closedBall x r, W z ≤ W a.1 + ⟪a.2, z - a.1⟫} := by
  let T := closedBall x r ×ˢ closedBall (0 : Point n) D
  let F (z : Point n) := {a : Point n × Point n | a ∈ T ∧ W z ≤ W a.1 + ⟪a.2, z - a.1⟫}
  have hT : IsCompact T := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hW : ContinuousOn (fun a : Point n × Point n => W a.1) T :=
    hc.comp' continuous_fst.continuousOn (fun _ h => h.1)
  have hF (z : Point n) : IsClosed (F z) :=
    hT.isClosed.isClosed_le continuousOn_const
      (hW.add (continuous_snd.inner (continuous_const.sub continuous_fst)).continuousOn)
  have heq : {a : Point n × Point n | a.1 ∈ closedBall x r ∧ a.2 ∈ closedBall 0 D ∧
      ∀ z ∈ closedBall x r, W z ≤ W a.1 + ⟪a.2, z - a.1⟫} =
      T ∩ ⋂ z ∈ closedBall x r, F z := by
    ext a
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact ⟨fun ⟨hy, hp, h⟩ => ⟨⟨hy, hp⟩, fun z hz => ⟨⟨hy, hp⟩, h z hz⟩⟩,
      fun ⟨⟨hy, hp⟩, h⟩ => ⟨hy, hp, fun z hz => (h z hz).2⟩⟩
  rw [heq]
  exact hT.inter_right (isClosed_biInter fun z _ => hF z)

/-- A slope in the closed half-size slope ball cannot support the function at the boundary. -/
private theorem upper_contact_mem_ball (hr : 0 < r)
    (hb : ∀ y ∈ sphere x r, W y ≤ b) (hm : b < W x)
    (hy : y ∈ closedBall x r) (hp : p ∈ closedBall 0 ((W x - b) / (2 * r)))
    (hu : ∀ z ∈ closedBall x r, W z ≤ W y + ⟪p, z - y⟫) : y ∈ ball x r := by
  apply mem_ball.mpr
  refine lt_of_le_of_ne (mem_closedBall.mp hy) ?_
  intro he
  have hs := hb y (mem_sphere.mpr he)
  have h := hu x (mem_closedBall_self hr.le)
  have hi := (le_abs_self _).trans (abs_real_inner_le_norm p (x - y))
  rw [← dist_eq_norm, dist_comm, he] at hi
  rw [mem_closedBall, dist_zero_right, le_div_iff₀ (by positivity)] at hp
  linarith only [hm, hp, hs, h, hi]

/-- A compact measurable family of upper contacts covers the entire half-size slope
ball. The slope map is Lipschitz on this family regardless of its behavior elsewhere. -/
theorem exists_compact_upper_contact_set (hr : 0 < r) (hA : 0 ≤ A)
    (hc : ContinuousOn W (closedBall x r))
    (hl : ∀ y ∈ closedBall x r, ∀ z ∈ closedBall x r,
      W y + ⟪P y, z - y⟫ - A * ‖z - y‖ ^ 2 ≤ W z)
    (hb : ∀ y ∈ sphere x r, W y ≤ b) (hm : b < W x) :
    ∃ S : Set (Point n), IsCompact S ∧ MeasurableSet S ∧ S ⊆ ball x r ∧
      (∀ y ∈ S, ∀ z ∈ closedBall x r, W z ≤ W y + ⟪P y, z - y⟫) ∧
      ball 0 ((W x - b) / (2 * r)) ⊆ Set.image P S ∧
      ∃ L : ℝ≥0, LipschitzOnWith L P S := by
  let D := (W x - b) / (2 * r)
  let T := {a : Point n × Point n | a.1 ∈ closedBall x r ∧ a.2 ∈ closedBall 0 D ∧
    ∀ z ∈ closedBall x r, W z ≤ W a.1 + ⟪a.2, z - a.1⟫}
  let S := Set.image Prod.fst T
  have hS : IsCompact S := (isCompact_upper_contact_pairs hc D).image continuous_fst
  have hpair (y p : Point n) (h : (y, p) ∈ T) : y ∈ ball x r ∧ P y = p := by
    have hy := upper_contact_mem_ball hr hb hm h.1 h.2.1 h.2.2
    have hK := mem_of_superset (isOpen_ball.mem_nhds hy) ball_subset_closedBall
    exact ⟨hy, eq_of_lower_quadratic_upper_affine hA hK (hl y h.1) h.2.2⟩
  have hsub : S ⊆ ball x r := by
    rintro _ ⟨⟨y, p⟩, h, rfl⟩
    exact (hpair y p h).1
  have hmem (y : Point n) (hy : y ∈ S) : (y, P y) ∈ T := by
    obtain ⟨⟨z, p⟩, h, rfl⟩ := hy
    change (z, P z) ∈ T
    rwa [(hpair z p h).2]
  have hu (y : Point n) (hy : y ∈ S) :
      ∀ z ∈ closedBall x r, W z ≤ W y + ⟪P y, z - y⟫ := (hmem y hy).2.2
  refine ⟨S, hS, hS.measurableSet, hsub, hu, ?_, ?_⟩
  · intro p hp
    have hcont : ContinuousOn (fun y => W y - ⟪p, y⟫) (closedBall x r) :=
      hc.sub (continuous_const.inner continuous_id).continuousOn
    obtain ⟨y, hy, hmax⟩ := (isCompact_closedBall x r).exists_isMaxOn
      ⟨x, mem_closedBall_self hr.le⟩ hcont
    have h : (y, p) ∈ T := by
      refine ⟨hy, ball_subset_closedBall hp, ?_⟩
      intro z hz
      have hle : W z - ⟪p, z⟫ ≤ W y - ⟪p, y⟫ := hmax hz
      change W z ≤ W y + ⟪p, z - y⟫
      rw [inner_sub_right]
      linarith only [hle]
    exact ⟨y, ⟨(y, p), h, rfl⟩, (hpair y p h).2⟩
  · apply lipschitzOnWith_contact_slope (D := D) hA hS hsub hl hu
    intro y hy
    simpa only [mem_closedBall, dist_zero_right] using (hmem y hy).2.1

end EndpointFN.Foundation

end
