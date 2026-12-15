module

public import EndpointFN.Foundation.PerronRhsBasic
import EndpointFN.Foundation.SourceAverages
import EndpointFN.Foundation.TransferCover
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Redistributing the part of a nonnegative source above a threshold

The replacement is bounded by a fixed multiple of the threshold. The price
is a controlled enlargement of its support. A nonpositive supersolution
with zero trace preserves the order needed for the maximum principle.
-/

public section

open MeasureTheory Set Metric

namespace EndpointFN.Foundation

variable {n : ℕ} {l L : ℝ}

theorem exists_source_transfer (hn : 2 ≤ n) (hl : 0 < l) (hlL : l ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (Point n)) (x : Point n) (R s t : ℝ) (f : Point n → ℝ),
    IsOpen U → closedBall x (R+s) ⊆ U → 0 < s → 0 < t →
    Continuous f → (∀ y, 0 ≤ f y) → tsupport f ⊆ closedBall x R →
    volume.real (tsupport f) ≤ s^n * volume.real (ball (0 : Point n) 1) →
    (∫ y, f y ^ n) ≤ (t*s)^n * volume.real (ball (0 : Point n) 1) →
    ∃ g m : Point n → ℝ, Continuous g ∧ (∀ y, 0 ≤ g y) ∧
      (∀ y, g y ≤ C*t) ∧ tsupport g ⊆ closedBall x (R+s) ∧
      volume.real (tsupport g) ≤ (5*s)^n * volume.real (ball (0 : Point n) 1) ∧
      ContinuousOn m (closure U) ∧ (∀ y, m y ≤ 0) ∧ (∀ y ∈ frontier U, m y = 0) ∧
      ordinary_supersolution_rhs (pucci L l) U m (fun y => -f y + g y) := by
  classical
  obtain ⟨C,hC,htr⟩ := exists_transfer_from_cover hn hl hlL
  let V := volume.real (ball (0 : Point n) 1)
  have hV : 0 < V := positive_real_volume_ball _ one_pos
  let D := 101*(1+V)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨2 + C*D*64^n, by positivity, ?_⟩
  intro U x R s t f hU hsubset hs ht hc hf hR hsm hi
  have hk : HasCompactSupport f := (isCompact_closedBall x R).of_isClosed_subset
    (isClosed_tsupport f) hR
  obtain ⟨I,r,hI,hcov,hr,ho,hvol⟩ := exists_source_cover (by omega) hc hk hf ht hs hi
  have houter (z) (hz : z ∈ I) : closedBall z (15*r z) ⊆ closedBall x (R+s) := by
    intro y hy
    rw [mem_closedBall] at hy ⊢
    linarith only [dist_triangle y z x,hy,(hr z hz).2.1,mem_closedBall.mp (hR (hI hz))]
  obtain ⟨w,m,hwc,_,hw,hwb,hmc,hm,hmb,hms⟩ := htr U f (D*t) (2*t) I r hU hc hf
    (by positivity) (by positivity) (fun z hz => ⟨(hr z hz).1,
      (closedBall_subset_closedBall (by linarith only [(hr z hz).1] : 10*r z ≤ 15*r z)).trans
        ((houter z hz).trans hsubset), (hr z hz).2.2⟩) hcov
  let g := fun y => min (f y) (2*t) + w y
  let S := ⋃ i ∈ I, closedBall i (15*r i)
  have hSk : IsCompact S :=
    I.finite_toSet.isCompact_biUnion fun i _ => isCompact_closedBall _ _
  have hcover : tsupport g ⊆ tsupport f ∪ S := by
    apply closure_minimal _ ((isClosed_tsupport f).union hSk.isClosed)
    intro y hy
    by_contra h
    obtain ⟨ha,hb⟩ := not_or.mp h
    have hfy := not_ne_iff.mp fun hne => ha (subset_tsupport f hne)
    have hwz : w y = 0 := by
      have hzero : ∑ i ∈ I, (closedBall i (15*r i)).indicator (fun _ => (1:ℝ)) y = 0 :=
        Finset.sum_eq_zero fun i him => indicator_of_notMem
          (fun hmem => hb (mem_iUnion₂.mpr ⟨i,him,hmem⟩)) _
      exact le_antisymm (by simpa only [hzero,mul_zero] using hwb y) (hw y)
    exact hy (by unfold g; rw [hfy,hwz,min_eq_left (by positivity),add_zero])
  have hout : tsupport g ⊆ closedBall x (R+s) :=
    hcover.trans (union_subset (hR.trans (closedBall_subset_closedBall (by linarith)))
      (iUnion₂_subset houter))
  refine ⟨g,m,(hc.min continuous_const).add hwc,
    fun y => add_nonneg (le_min (hf y) (by positivity)) (hw y),?_,hout,?_,hmc,hm,hmb,?_⟩
  · intro y
    have hle := (hwb y).trans (mul_le_mul_of_nonneg_left (ho y)
      (show 0 ≤ C * (D*t) by positivity))
    exact (add_le_add (min_le_right _ _) hle).trans_eq (by ring)
  · refine (measureReal_mono hcover (hk.isCompact.union hSk).measure_lt_top.ne).trans
      ((measureReal_union_le _ _).trans ((add_le_add hsm hvol).trans ?_))
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ hV.le
    have hh := pow_add_pow_le (n := n) (show 0 ≤ s by positivity)
      (show 0 ≤ 4*s by positivity) (by omega)
    exact hh.trans_eq (by congr 1; ring)
  · simpa only [g,add_assoc] using hms

end EndpointFN.Foundation
end
