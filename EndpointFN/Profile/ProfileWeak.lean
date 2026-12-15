module

public import EndpointFN.Profile.ProfileCompact
import EndpointFN.Foundation.MaximalCover
import Mathlib.Tactic.Ring

/-! # Critical distribution estimate in Proposition 7.1

For a majorant of the form A r^(α-1) the level t lies inside the ball
of radius (t/A)^(1/(α-1)). Its volume cancels the factor t^p exactly.
-/

public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace EndpointFN.Profile

open EndpointFN.Foundation

variable {n : ℕ} {α p A C δ : ℝ} {g : Point n → ℝ} {K : Set (Point n)}

/-- Distribution estimate on an arbitrary set for a multiple of the critical power. -/
theorem profile_power_tail (ha1 : α < 1) (hp : p * (1 - α) = (n : ℝ))
    (hA : 0 < A) (hg : ∀ x ∈ K, x ≠ 0 → |g x| ≤ A * ‖x‖ ^ (α - 1))
    {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (t ^ p) * volume {x ∈ K | t < |g x|} ≤
      ENNReal.ofReal (A ^ p * volume.real (ball (0 : Point n) 1)) := by
  let r := (t / A) ^ (α - 1)⁻¹
  have hq := div_pos ht hA
  have hr : 0 < r := Real.rpow_pos_of_pos hq _
  have ha := sub_neg.mpr ha1
  have he : r ^ (α - 1) = t / A := by
    unfold r
    rw [← Real.rpow_mul hq.le, inv_mul_cancel₀ ha.ne, Real.rpow_one]
  have hs : {x ∈ K | t < |g x|} ⊆ ball (0 : Point n) r := by
    rintro x ⟨hx, hxt⟩
    by_cases hzero : x = 0
    · exact hzero.symm ▸ mem_ball_self hr
    rw [mem_ball_zero_iff]
    apply (Real.rpow_lt_rpow_iff_of_neg hr (norm_pos_iff.mpr hzero) ha).mp
    rw [he]
    exact (div_lt_iff₀' hA).mpr (hxt.trans_le (hg x hx hzero))
  have hpow : (α - 1)⁻¹ * (n : ℝ) = -p := by
    rw [← hp, show 1 - α = -(α - 1) by ring, mul_neg, mul_neg, ← mul_assoc,
      mul_comm _ p, mul_assoc, inv_mul_cancel₀ ha.ne, mul_one]
  have hcancel : t ^ p * r ^ n = A ^ p := by
    unfold r
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le, hpow, Real.rpow_neg hq.le,
      Real.div_rpow ht.le hA.le, inv_div, mul_div_cancel₀ _ (Real.rpow_pos_of_pos ht p).ne']
  refine (mul_le_mul_right (measure_mono hs) _).trans_eq ?_
  rw [← ofReal_measureReal (measure_ball_lt_top.ne :
      volume (ball (0 : Point n) r) ≠ ⊤),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), real_volume_ball _ hr,
    ← mul_assoc, hcancel]

/-- The radial power itself has the weak bound, independently of the compact set. -/
theorem profile_power_weak (hp : 0 < p) (ha1 : α < 1) (he : p * (1 - α) = (n : ℝ)) :
    local_weak_lp p (ball 0 1) (fun x : Point n => ‖x‖ ^ (α - 1)) := by
  refine ⟨hp, isOpen_ball, ?_⟩
  intro K _ _
  refine ⟨(show Measurable (fun x : Point n => ‖x‖ ^ (α - 1)) by fun_prop).aestronglyMeasurable,
    1 ^ p * volume.real (ball (0 : Point n) 1), by positivity, ?_⟩
  intro t ht
  apply profile_power_tail ha1 he one_pos _ ht
  intro x _ _
  rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul]

/-- The threshold case m=1 for a continuous punctured source, with a compact-dependent
constant absorbing the bounded part of the source outside the smaller ball. -/
theorem profile_weak_threshold (hn : 2 ≤ n) (ha1 : α < 1)
    (hp : 0 < p) (he : p * (1 - α) = (n : ℝ)) (hg : ContinuousOn g (ball 0 1 \ {0}))
    (hC : 0 < C) (hδ : 0 < δ)
    (hu : ∀ x ∈ ball 0 1 \ {0}, ‖x‖ < δ → |g x| ≤ C * ‖x‖ ^ (α - 1)) :
    local_weak_lp p (ball 0 1) g := by
  refine ⟨hp, isOpen_ball, ?_⟩
  intro K hK hsub
  obtain ⟨B, hB⟩ := profile_annular_bound hg hK hsub hδ
  have hA : 0 < max C B := hC.trans_le (le_max_left _ _)
  refine ⟨(profile_measurable hn hg).mono_measure (Measure.restrict_mono_set _ hsub),
    (max C B) ^ p * volume.real (ball (0 : Point n) 1), by positivity, ?_⟩
  intro t ht
  apply profile_power_tail ha1 he hA _ ht
  intro x hx hx₀
  by_cases h : ‖x‖ < δ
  · exact (hu x ⟨hsub hx, hx₀⟩ h).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _))
  have hpow := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (norm_pos_iff.mpr hx₀)
    (mem_ball_zero_iff.mp (hsub hx)).le (sub_nonpos.mpr ha1.le)
  exact ((hB x ⟨hx, mt mem_ball_zero_iff.mp h⟩).trans (le_max_right _ _)).trans
    (le_mul_of_one_le_right hA.le hpow)

end EndpointFN.Profile

end
