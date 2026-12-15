module

public import EndpointFN.Foundation.GlobalContacts
import EndpointFN.Foundation.ApertureExtension
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # From contacts of the replacement error to global contacts -/

public section

open Set MeasureTheory Metric
open scoped RealInnerProductSpace

namespace EndpointFN.Foundation

variable {n : ℕ} {M C E A ε r : ℝ} {v h : Point n → ℝ} {y p : Point n}

private theorem small_complement (hn : 0 < n) {S T : Set (Point n)}
    (hs : IsCompact S) (hsub : S ⊆ closedBall y r)
    (hle : (1-ε) * volume.real (ball y r) ≤ volume.real S)
    (ht : ∀ z ∈ S, z ∈ closedBall (0 : Point n) 1 → z ∈ T) :
    volume.real ((ball 0 1 \ T) ∩ closedBall y r) ≤ ε * volume.real (ball y r) := by
  let : NeZero n := ⟨hn.ne'⟩
  have hsub' : (ball 0 1 \ T) ∩ closedBall y r ⊆ closedBall y r \ S :=
    fun z hz => ⟨hz.2,fun h => hz.1.2 (ht z h (ball_subset_closedBall hz.1.1))⟩
  have hsum := measureReal_sdiff_add_inter (s := closedBall y r) (μ := volume)
    hs.measurableSet measure_closedBall_lt_top.ne
  rw [inter_eq_self_of_subset_right hsub,Measure.addHaar_real_closedBall_eq_addHaar_real_ball]
    at hsum
  refine (measureReal_mono hsub' ((measure_mono sdiff_subset).trans_lt
    measure_closedBall_lt_top).ne).trans ?_
  linarith only [hsum,hle]

theorem exceptional_bound_of_error_contacts (hn : 0 < n) (hM : 0 < M) (hr : 0 < r)
    (hr₄ : r ≤ 4) (hC : 1 ≤ C) (hEC : 2*E+1 ≤ C)
    (hA : 10*(C+1) ≤ A) (hp : ‖p‖ ≤ 2*M) :
    let u := fun x => v x - v y - ⟪p,x-y⟫
    (∀ x ∈ closedBall 0 4096, -(M/2)*‖x-y‖^2 ≤ u x) →
    (∀ x ∈ closedBall y r, u x ≤ C*M*r^2) →
    (∀ z ∈ closedBall y r, ∃ q : Point n, ‖q‖ ≤ E*M*r ∧
      ∀ w ∈ closedBall y (2*r), |h w - h z - ⟪q,w-z⟫| ≤ E*M*‖w-z‖^2) →
    ContinuousOn (h-u) (closedBall y (2*r)) →
    (1-ε) * volume.real (ball y r) ≤ volume.real
      (upper_contacts (h-u) (closedBall y (2*r)) (closedBall y r) M (M*r) 0) →
    volume.real ((ball 0 1 \ good_contacts v (A*M)) ∩ closedBall y r) ≤
      ε * volume.real (ball y r) := by
  intro u hlow hub hexp hc hvol
  have hK := isCompact_upper_contacts hc (isCompact_closedBall y r)
    (closedBall_subset_closedBall (by linarith : r ≤ 2*r)) M (M*r) 0
  apply small_complement hn hK upper_contacts_subset hvol
  rintro z ⟨hz,d,hd,ht⟩ hz'
  obtain ⟨q,hq,hs⟩ := hexp z hz
  have hnorm : ‖q-d‖ ≤ C*M*r := by
    have hb := mul_le_mul_of_nonneg_right (show E+1 ≤ C by linarith) (mul_pos hM hr).le
    exact (norm_sub_le _ _).trans (by linarith only [hq,hd,hb])
  refine upper_contacts_neg_of_local hM hr hr₄ hC hA hz' hz hp hnorm hlow (hub z hz) ?_
  intro w hw
  change -(C*M/2)*‖w-z‖^2 ≤ u w - u z - ⟪q-d,w-z⟫
  rw [inner_sub_left]
  have ht' := ht w hw
  simp only [Pi.sub_apply] at ht'
  have hbound := mul_le_mul_of_nonneg_right hEC (mul_nonneg hM.le (sq_nonneg ‖w-z‖))
  linarith only [(abs_le.mp (hs w hw)).1,ht',hbound]

end EndpointFN.Foundation
end
