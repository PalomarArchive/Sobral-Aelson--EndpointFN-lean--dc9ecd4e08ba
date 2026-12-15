module

public import EndpointFN.Frozen.Point
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! # Lⁿ estimate for the mean of sources on geometric scales

At each point the first nonzero term's upper bound controls the sum. In
particular, one can integrate before paying for the number of scales.
-/

public section

open MeasureTheory Set Metric

namespace EndpointFN.Foundation

variable {n J : ℕ} {s C A : ℝ} {g : ℕ → Point n → ℝ}

private theorem source_sum_le (hn : 0 < n) (hC : 0 < C) (y : Point n)
    (h : ∀ j < J, 0 ≤ g j y ∧ g j y ≤ C/2^j) :
    (∑ j ∈ Finset.range J, g j y) ≤ 2*C ∧
    (∑ j ∈ Finset.range J, g j y)^n ≤
      ∑ j ∈ Finset.range J, (tsupport (g j)).indicator
        (fun _ => (2*(C/2^j))^n) y := by
  induction J generalizing C g with
  | zero => simp [zero_pow hn.ne',hC.le]
  | succ J ih =>
    obtain ⟨h₁,h₂⟩ := ih (g := fun j => g (j+1)) (half_pos hC) (by
      intro j hj
      obtain ⟨hp,hb⟩ := h (j+1) (by omega)
      exact ⟨hp,by rw [div_div, mul_comm, ← pow_succ]; exact hb⟩)
    have hp : 0 ≤ ∑ j ∈ Finset.range (J+1), g j y :=
      Finset.sum_nonneg fun j hj => (h j (Finset.mem_range.mp hj)).1
    have hb : ∑ j ∈ Finset.range (J+1), g j y ≤ 2*C := by
      have h₀ := (h 0 (by omega)).2
      rw [pow_zero,div_one] at h₀
      rw [Finset.sum_range_succ']
      linarith only [h₀,h₁]
    refine ⟨hb,?_⟩
    rw [Finset.sum_range_succ' (fun j => (tsupport (g j)).indicator
        (fun _ => (2*(C/2^j))^n) y)]
    by_cases hy : y ∈ tsupport (g 0)
    · rw [indicator_of_mem hy,pow_zero,div_one]
      exact (pow_le_pow_left₀ hp hb _).trans (le_add_of_nonneg_left (Finset.sum_nonneg
        fun _ _ => indicator_nonneg (fun _ _ => by positivity) _))
    · have hz : g 0 y = 0 := not_ne_iff.mp fun hne => hy (subset_tsupport (g 0) hne)
      rw [indicator_of_notMem hy,add_zero,Finset.sum_range_succ',hz,add_zero]
      exact h₂.trans_eq (Finset.sum_congr rfl fun j _ => by rw [div_div, mul_comm (2:ℝ) (2^j), pow_succ])

/-- The J-th root is never taken. The gain is J/J^n on n-th powers. -/
theorem source_mean_integral (hn : 0 < n) (hC : 0 < C) (hA : 0 < A) (hs : 0 < s)
    (hc : ∀ j, Continuous (g j)) (hk : ∀ j < J, HasCompactSupport (g j))
    (hg : ∀ j < J, ∀ y, 0 ≤ g j y ∧ g j y ≤ (C*A/s)/2^j)
    (hv : ∀ j < J, volume.real (tsupport (g j)) ≤
      (5*(2^j*s))^n * volume.real (ball (0 : Point n) 1)) :
    (∫ y, ((∑ j ∈ Finset.range J, g j y) / (J : ℝ)) ^ n) ≤
      ((J:ℝ) * ((10*C*A)^n * volume.real (ball (0 : Point n) 1))) / (J:ℝ)^n := by
  let B := C*A/s
  let b := fun j : ℕ => (tsupport (g j)).indicator (fun _ => (2*(B/2^j))^n)
  have hb (j) (hj : j ∈ Finset.range J) : Integrable (b j) :=
    (integrableOn_const (hk j (Finset.mem_range.mp hj)).isCompact.measure_lt_top.ne).integrable_indicator
      (isClosed_tsupport _).measurableSet
  let K := ⋃ j ∈ Finset.range J, tsupport (g j)
  have hkc : IsCompact K := (Finset.range J).finite_toSet.isCompact_biUnion
    fun j hj => (hk j (Finset.mem_range.mp hj)).isCompact
  have hi : Integrable (fun y => (∑ j ∈ Finset.range J, g j y)^n) := by
    apply ((continuous_finsetSum _ fun i _ => hc i).pow n).integrable_of_hasCompactSupport
    apply HasCompactSupport.intro hkc
    intro y hy
    rw [Pi.pow_apply,Finset.sum_eq_zero (fun j hj => not_ne_iff.mp fun hne =>
      hy (mem_iUnion₂.mpr ⟨j,hj,subset_tsupport (g j) hne⟩)),zero_pow hn.ne']
  simp only [div_pow,integral_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (integral_mono hi (integrable_finsetSum _ hb)
    (fun y => (source_sum_le hn (show 0 < B by unfold B; positivity) y
      (fun j hj => hg j hj y)).2)).trans ?_
  rw [integral_finsetSum _ hb]
  have hsub (j) (hj : j ∈ Finset.range J) : (∫ y, b j y) ≤
      (10*C*A)^n * volume.real (ball (0 : Point n) 1) := by
    unfold b
    rw [integral_indicator (isClosed_tsupport _).measurableSet,setIntegral_const,smul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (hv j (Finset.mem_range.mp hj))
      (by unfold B; positivity : 0 ≤ (2*(B/2^j))^n)).trans_eq ?_
    rw [mul_right_comm, ← mul_pow]
    have he : 5*(2^j*s)*(2*(B/2^j)) = 10*C*A := by
      unfold B
      field_simp
      ring
    rw [he]
  exact (Finset.sum_le_card_nsmul _ _ _ hsub).trans_eq (by rw [Finset.card_range,nsmul_eq_mul])

theorem source_mean_half (hn : 2 ≤ n) (hA : 0 < A)
    (hJ : 0 < J) (hb : (20*C)^n ≤ (J:ℝ)) :
    ((J:ℝ) * ((10*C*A)^n * volume.real (ball (0 : Point n) 1))) / (J:ℝ)^n ≤
      (A/2)^n * volume.real (ball (0 : Point n) 1) := by
  have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hp : (J:ℝ)*(20*C)^n ≤ (J:ℝ)^n := by
    refine (mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ J)).trans ?_
    rw [← sq]
    exact pow_le_pow_right₀ hJ' hn
  apply (div_le_iff₀ (by positivity : 0 < (J:ℝ)^n)).mpr
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp (by positivity))
  apply le_of_eq
  rw [show 10*C*A = (A/2)*(20*C) by ring, mul_pow]
  ring

end EndpointFN.Foundation
end
