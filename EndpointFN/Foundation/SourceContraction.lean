module

public import EndpointFN.Foundation.PerronRhsBasic
import EndpointFN.Foundation.SourceTransfer
import EndpointFN.Foundation.SourceMean
import EndpointFN.Foundation.MaximalCover
import EndpointFN.Foundation.TransferAverage
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Reducing the Lⁿ size by a factor two in one finite step -/

public section

open MeasureTheory Set Metric

namespace EndpointFN.Foundation

variable {n : ℕ} {l L : ℝ}

theorem exists_source_contraction (hn : 2 ≤ n) (hl : 0 < l) (hlL : l ≤ L) :
    ∃ D : ℝ, 2 ≤ D ∧
    ∀ (U : Set (Point n)) (x : Point n) (R s A : ℝ) (f : Point n → ℝ),
    IsOpen U → closedBall x (R+D*s) ⊆ U → 0 < s → 0 < A →
    Continuous f → (∀ y, 0 ≤ f y) → tsupport f ⊆ closedBall x R →
    volume.real (tsupport f) ≤ s^n * volume.real (ball (0 : Point n) 1) →
    (∫ y, f y ^ n) ≤ A^n * volume.real (ball (0 : Point n) 1) →
    ∃ g m : Point n → ℝ, Continuous g ∧ (∀ y, 0 ≤ g y) ∧
      tsupport g ⊆ closedBall x (R+D*s) ∧
      volume.real (tsupport g) ≤ (D*s)^n * volume.real (ball (0 : Point n) 1) ∧
      (∫ y, g y ^ n) ≤ (A/2)^n * volume.real (ball (0 : Point n) 1) ∧
      ContinuousOn m (closure U) ∧ (∀ y, m y ≤ 0) ∧ (∀ y ∈ frontier U, m y = 0) ∧
      ordinary_supersolution_rhs (pucci L l) U m (fun y => -f y + g y) := by
  obtain ⟨C,hC,hstep⟩ := exists_source_transfer hn hl hlL
  obtain ⟨J,hJ⟩ := exists_nat_gt ((20*C)^n)
  have hJp : 0 < (J:ℝ) := lt_trans (by positivity) hJ
  have hj : 0 < J := by exact_mod_cast hJp
  have hj' : (1:ℝ) ≤ J := by exact_mod_cast hj
  let D := (J:ℝ)*(5*2^J)
  have hDb : 5*2^J ≤ D := le_mul_of_one_le_left (by positivity) hj'
  have ht : (1:ℝ) ≤ 2^J := one_le_pow₀ (by norm_num)
  refine ⟨D,by linarith,?_⟩
  intro U x R s A f hU hsub hs hA hc hf hR hv hi
  let b := fun j : ℕ => (2:ℝ)^(min j J)*s
  have hb (j) : 0 < b j := by unfold b; positivity
  have hb' (j) : s ≤ b j :=
    le_mul_of_one_le_left hs.le (one_le_pow₀ (by norm_num))
  have hbJ (j) : b j ≤ 2^J*s :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (min_le_right _ _)) hs.le
  have hbD (j) : b j ≤ D*s := (hbJ j).trans
    (mul_le_mul_of_nonneg_right (by linarith) hs.le)
  have hs₁ (j) := hstep U x R (b j) (A/b j) f hU
    ((closedBall_subset_closedBall (add_le_add_right (hbD j) _)).trans hsub)
    (hb j) (div_pos hA (hb j)) hc hf hR
    (hv.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le (hb' j) n)
      measureReal_nonneg)) (by rw [div_mul_cancel₀ _ (hb j).ne']; exact hi)
  choose g m hgc hg hle hgs hgv hm using hs₁
  obtain ⟨M,hM⟩ := average_source_transfer hn hl hlL J hj hU f g m hc hgc hm
  let G := fun y => (∑ j ∈ Finset.range J, g j y) / (J:ℝ)
  have hgk (j) : IsCompact (tsupport (g j)) :=
    (isCompact_closedBall x _).of_isClosed_subset (isClosed_tsupport _) (hgs j)
  let S := ⋃ j ∈ Finset.range J, tsupport (g j)
  have hsk : IsCompact S := (Finset.range J).finite_toSet.isCompact_biUnion fun j _ => hgk j
  have hsG : tsupport G ⊆ S := by
    apply closure_minimal _ hsk.isClosed
    intro y hy
    by_contra hout
    apply hy
    unfold G
    rw [Finset.sum_eq_zero (fun j hjm => not_ne_iff.mp fun hne =>
        hout (mem_iUnion₂.mpr ⟨j,hjm,subset_tsupport (g j) hne⟩)),zero_div]
  refine ⟨G,M,(continuous_finsetSum _ (fun j _ => hgc j)).div_const _,
    fun y => div_nonneg (Finset.sum_nonneg fun j _ => hg j y) hJp.le,
    hsG.trans (iUnion₂_subset fun j _ => (hgs j).trans
      (closedBall_subset_closedBall (add_le_add_right (hbD j) _))),?_,?_,hM⟩
  · have hbase := positive_real_volume_ball (0 : Point n) one_pos
    refine (measureReal_mono hsG hsk.measure_lt_top.ne).trans
      ((measureReal_biUnion_finset_le (Finset.range J) (fun j => tsupport (g j))).trans ?_)
    have hbound (j : ℕ) : volume.real (tsupport (g j)) ≤
        (5*(2^J*s))^n * volume.real (ball (0 : Point n) 1) :=
      (hgv j).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (mul_nonneg (by norm_num) (hb j).le)
        (mul_le_mul_of_nonneg_left (hbJ j) (by norm_num)) n) hbase.le)
    refine (Finset.sum_le_card_nsmul _ _ _ (fun j _ => hbound j)).trans ?_
    rw [Finset.card_range,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (le_self_pow₀ hj' (by omega : n ≠ 0))
      (by positivity : 0 ≤ (5*(2^J*s))^n * volume.real (ball (0 : Point n) 1))).trans_eq ?_
    unfold D
    simp only [mul_pow]
    ring
  · refine le_trans (source_mean_integral (by omega : 0 < n) hC hA hs hgc
      (fun j _ => hgk j) ?_ ?_) (source_mean_half hn hA hj hJ.le)
    · intro j hlt y
      refine ⟨hg j y,(hle j y).trans_eq ?_⟩
      unfold b
      rw [min_eq_left hlt.le]
      field_simp
    · intro j hlt
      simpa only [b,min_eq_left hlt.le] using hgv j

end EndpointFN.Foundation
end
