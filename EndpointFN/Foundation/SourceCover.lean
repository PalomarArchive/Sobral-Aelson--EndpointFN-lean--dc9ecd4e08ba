module

public import EndpointFN.Foundation.MaximalCover

/-! # Finite covers adapted to the distance from a low-average point -/

public section

open MeasureTheory Metric Set

namespace EndpointFN.Foundation

variable {n : ℕ} {s : ℝ} {Z : Set (Point n)}

private theorem dist_cover_overlap (I : Finset (Point n)) (r : Point n → ℝ)
    (he : ∀ x, 100 * r x = infDist x Zᶜ)
    (hr : ∀ x ∈ I, 0 < r x)
    (hd : (↑I : Set (Point n)).PairwiseDisjoint (fun i => ball i (r i)))
    (y : Point n) :
    (∑ x ∈ I, (closedBall x (15*r x)).indicator (fun _ => (1 : ℝ)) y) ≤ 64 ^ n := by
  classical
  let J := I.filter (fun x => y ∈ closedBall x (15*r x))
  have hsum : (∑ x ∈ I, (closedBall x (15*r x)).indicator (fun _ => (1 : ℝ)) y) =
      ∑ _x ∈ J, (1:ℝ) := by
    unfold J
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ => by simp [Set.indicator]
  rw [hsum]
  rcases J.eq_empty_or_nonempty with hj|hj
  · rw [hj, Finset.sum_empty]
    positivity
  have hsub : (↑J : Set (Point n)) ⊆ ↑I := fun _ hx => (Finset.mem_filter.mp hx).1
  have hb (x) (hx : x ∈ J) :
      r y / 2 ≤ r x ∧ r x ≤ 2 * r y ∧ ball x (r x) ⊆ ball y (32*r y) := by
    have hp := hr x (hsub hx)
    have hdist := mem_closedBall.mp (Finset.mem_filter.mp hx).2
    have h₁ := infDist_le_infDist_add_dist (x := y) (y := x) (s := Zᶜ)
    have h₂ := infDist_le_infDist_add_dist (x := x) (y := y) (s := Zᶜ)
    rw [← he, ← he] at h₁ h₂
    rw [dist_comm] at h₂
    refine ⟨by linarith, by linarith, ?_⟩
    intro z hz
    rw [mem_ball] at hz ⊢
    have := dist_triangle z x y
    rw [dist_comm x y] at this
    linarith
  obtain ⟨x,hx⟩ := hj
  have hp : 0 < r y / 2 := by linarith only [hr x (hsub hx), (hb x hx).2.1]
  have hv := positive_real_volume_ball (0 : Point n) hp
  apply le_of_mul_le_mul_right _ hv
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ x ∈ J, volume.real (ball x (r x)) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [one_mul,real_volume_ball _ hp,real_volume_ball _ (hr i (hsub hi))]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le (hb i hi).1 _)
        measureReal_nonneg
    _ = volume.real (⋃ i ∈ J, ball i (r i)) :=
      (measureReal_biUnion_finset (s := J) (f := fun i => ball i (r i)) (fun _ hi _ hj hij => hd (hsub hi) (hsub hj) hij) (fun _ _ => measurableSet_ball)
        (fun _ _ => measure_ball_lt_top.ne)).symm
    _ ≤ volume.real (ball y (32*r y)) :=
      measureReal_mono (iUnion₂_subset fun i hi => (hb i hi).2.2) measure_ball_lt_top.ne
    _ = _ := by
      rw [real_volume_ball _ (by linarith : 0 < 32 * r y),real_volume_ball _ hp,
        show 32*r y = 64*(r y/2) by ring, mul_pow,mul_assoc]

/-- Inside a small open set the selected radii satisfy uniform overlap and
upper bounds. Enlarging by a factor 101 reaches outside, so large averages
at that scale are excluded. -/
theorem exists_dist_cover (hn : 0 < n) (hs : 0 < s) (ho : IsOpen Z)
    (hz : ∀ K ⊆ Z, IsCompact K → volume.real K ≤
      (4*s)^n * volume.real (ball (0 : Point n) 1))
    {K : Set (Point n)} (hk : IsCompact K) (hK : K ⊆ Z) :
    ∃ (I : Finset (Point n)) (r : Point n → ℝ),
      (↑I : Set (Point n)) ⊆ K ∧ K ⊆ ⋃ i ∈ I, ball i (7/2 * r i) ∧
      (∀ x ∈ I, 0 < r x ∧ 15*r x ≤ s ∧ closedBall x (15*r x) ⊆ Z ∧
        ¬ball x (101*r x) ⊆ Z) ∧
      ∀ y, (∑ x ∈ I, (closedBall x (15*r x)).indicator (fun _ => (1 : ℝ)) y) ≤ 64 ^ n := by
  have hout (x : Point n) : ¬ closedBall x (5*s) ⊆ Z := by
    intro h
    have hle := (measureReal_mono ball_subset_closedBall measure_closedBall_lt_top.ne).trans
      (hz _ h (isCompact_closedBall _ _))
    rw [real_volume_ball _ (show 0 < 5*s by positivity)] at hle
    exact (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (by linarith : 4*s < 5*s)
      (by positivity) hn.ne') (positive_real_volume_ball _ one_pos)).not_ge hle
  have hne : Zᶜ.Nonempty := by
    obtain ⟨z,_,hz'⟩ := not_subset.mp (hout 0)
    exact ⟨z,hz'⟩
  let r := fun x => infDist x Zᶜ / 100
  have he : ∀ x, 100 * r x = infDist x Zᶜ := fun x => by unfold r; ring
  have hr (x) (hx : x ∈ K) : 0 < r x := by
    have hi := (infDist_pos_iff_notMem_closure (x := x) hne).mp
      (by rw [ho.isClosed_compl.closure_eq]; exact fun h => h (hK hx))
    exact div_pos hi (by norm_num)
  have hc : K ⊆ ⋃ i ∈ K, ball i (r i) := fun x hx =>
    mem_iUnion₂.mpr ⟨x,hx,mem_ball_self (hr x hx)⟩
  obtain ⟨I,hi,hd,hc'⟩ := compact_ball_selection (x := id) (ρ := r) hk hc
  refine ⟨I,r,hi,hc',?_,dist_cover_overlap I r he (fun x hx => hr x (hi hx)) hd⟩
  intro x hx
  have hp := hr x (hi hx)
  obtain ⟨z,hz',hzout⟩ := not_subset.mp (hout x)
  have hle := (infDist_le_dist_of_mem (x := x) (s := Zᶜ) (y := z) hzout)
  rw [← he,dist_comm] at hle
  refine ⟨hp,by linarith only [mem_closedBall.mp hz',hle,hs],?_,?_⟩
  · exact (closedBall_subset_ball (show 15 * r x < infDist x Zᶜ by
      rw [← he]; linarith)).trans ball_infDist_compl_subset
  · obtain ⟨y,hy,hxy⟩ := (infDist_lt_iff hne).mp
      (show infDist x Zᶜ < 101*r x by rw [← he]; linarith)
    exact fun h => hy (h (mem_ball.mpr (by rwa [dist_comm])))

end EndpointFN.Foundation
end
