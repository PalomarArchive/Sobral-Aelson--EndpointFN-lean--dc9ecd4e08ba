module

public import EndpointFN.Foundation.PerronRhsBasic
public import Mathlib.Topology.Algebra.Support
import EndpointFN.Foundation.PucciFamily
import EndpointFN.Foundation.RhsOrder
import EndpointFN.Foundation.SourceAverages
import EndpointFN.Foundation.SourceMajorant
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The ABP bound from a sequence of level-set bounds

Use successive differences of truncations. Their sum with the first
truncation recovers the source exactly once the truncation height exceeds
its maximum. At step k the height can grow by a factor B, but the small
support estimate gains a factor 1/(2D). The resulting geometric series is
uniform in the number of levels.
-/

public section

open Set Metric MeasureTheory

namespace EndpointFN.Foundation

variable {n : ℕ} {l L B D r t K : ℝ} {x : Point n} {f : Point n → ℝ}

/-- A difference of consecutive truncations is supported on the earlier
closed superlevel set and bounded by the later truncation height. -/
private theorem level_difference_bounds {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hc : Continuous f) (hf : ∀ y, 0 ≤ f y) (hs : tsupport f ⊆ closedBall x (2 * r))
    (s : ℝ) (hlev : volume.real {y | a ≤ f y} ≤ s ^ n * volume.real (ball (0 : Point n) 1)) :
    let g := fun y => min (f y) b - min (f y) a
    Continuous g ∧ (∀ y, 0 ≤ g y) ∧ (∀ y, g y ≤ b) ∧
      tsupport g ⊆ closedBall x (2 * r) ∧
      volume.real (tsupport g) ≤ s ^ n * volume.real (ball (0 : Point n) 1) := by
  intro g
  have hk : HasCompactSupport f :=
    (isCompact_closedBall x _).of_isClosed_subset (isClosed_tsupport _) hs
  have hsub : tsupport g ⊆ {y | a ≤ f y} := by
    apply closure_minimal _ (isClosed_le continuous_const hc)
    intro y hy
    apply le_of_not_gt
    intro h
    exact hy (by unfold g; rw [min_eq_left (h.le.trans hab), min_eq_left h.le, sub_self])
  refine ⟨(hc.min continuous_const).sub (hc.min continuous_const),
    fun y => sub_nonneg.mpr (min_le_min le_rfl hab),
    fun y => (sub_le_self _ (le_min (hf y) ha.le)).trans (min_le_right _ _), ?_, ?_⟩
  · exact hsub.trans fun _ hy => hs (subset_tsupport f (ne_of_gt (ha.trans_le hy)))
  · exact (measureReal_mono hsub (compact_level_set_of_pos hc hk ha).measure_lt_top.ne).trans hlev

private theorem level_bound_le_geometric (hK : 0 < K) (hD : 2 ≤ D)
    (hB : 1 < B) (hBD : B ≤ (3 / 2) * D) (ht : 0 < t) (k : ℕ) :
    K * r * (t * B ^ (k + 1) * (r / D ^ k) / 2 ^ k) ≤
      K * ((3 / 2) * D) * (3 / 4) ^ k * r ^ 2 * t := by
  have hD' : 0 < D := by linarith only [hD]
  have hB' := zero_lt_one.trans hB
  have hratio : B / (2 * D) ≤ 3 / 4 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [hBD])
  calc
    _ = K * B * (B / (2 * D)) ^ k * r ^ 2 * t := by
      rw [pow_succ, div_pow, mul_pow]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hBD hK.le)
        (pow_le_pow_left₀ (by positivity) hratio k) (by positivity) (by positivity))
      (sq_nonneg _)) ht.le

/-- A single nonnegative supersolution on the larger ball controls the full
source. The constants work simultaneously for all admissible choices of B. -/
theorem exists_pucci_majorant_of_levels (hn : 2 ≤ n) (hl : 0 < l) (hlL : l ≤ L) :
    ∃ D : ℝ, 2 ≤ D ∧ ∃ C : ℝ, 0 < C ∧
      ∀ B : ℝ, 1 < B → B ≤ (3 / 2) * D →
      ∀ (x : Point n) (r t : ℝ) (f : Point n → ℝ), 0 < r → 0 < t →
      Continuous f → (∀ y, 0 ≤ f y) → tsupport f ⊆ closedBall x (2 * r) →
      (∀ k : ℕ, volume.real {y | t * B ^ k ≤ f y} ≤
        (r / D ^ k) ^ n * volume.real (ball (0 : Point n) 1)) →
      ∃ v : Point n → ℝ, ContinuousOn v (closedBall x (4 * r)) ∧
        ordinary_supersolution_rhs (pucci L l) (ball x (4 * r)) v (-f) ∧
        ∀ y ∈ closedBall x (4 * r), 0 ≤ v y ∧ v y ≤ C * r ^ 2 * t := by
  obtain ⟨D, hD, K, hK, hsmall⟩ := exists_pucci_small_support_majorant hn hl hlL
  obtain ⟨C₀, hC₀, hbase⟩ := exists_pucci_bounded_majorant hn hl hlL
  let C₁ := K * ((3 / 2) * D)
  have hD' : 0 < D := by linarith only [hD]
  have hC₁ : 0 < C₁ := by unfold C₁; positivity
  refine ⟨D, hD, C₀ + C₁ * 4, by positivity, ?_⟩
  intro B hB hBD x r t f hr ht hc hf hs hlev
  have hB' := zero_lt_one.trans hB
  let T := fun k : ℕ => fun y => min (f y) (t * B ^ k)
  have hT (k) : Continuous (T k) := hc.min continuous_const
  let P := fun k : ℕ => C₀ + C₁ * ∑ i ∈ Finset.range k, (3 / 4 : ℝ) ^ i
  have hmaj (k : ℕ) : ∃ v : Point n → ℝ, ContinuousOn v (closedBall x (4 * r)) ∧
      ordinary_supersolution_rhs (pucci L l) (ball x (4 * r)) v (-(T k)) ∧
      ∀ y ∈ closedBall x (4 * r), 0 ≤ v y ∧ v y ≤ P k * r ^ 2 * t := by
    induction k with
    | zero =>
      have hT₀ : T 0 = fun y => min (f y) t := by simp only [T, pow_zero, mul_one]
      have hP₀ : P 0 = C₀ := by simp [P]
      rw [hT₀, hP₀]
      apply hbase x r t _ hr ht (hc.min continuous_const)
        (fun y => le_min (hf y) ht.le) (fun _ => min_le_right _ _)
      apply Subset.trans _ hs
      apply closure_mono
      intro y hy
      exact fun h => hy (by change min (f y) t = 0; rw [h, min_eq_left ht.le])
    | succ k ih =>
      obtain ⟨v, hvc, hv, hvb⟩ := ih
      have hlt : t * B ^ k ≤ t * B ^ (k + 1) := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hB.le (Nat.le_succ k)) ht.le
      obtain ⟨hgc, hg, hgh, hgs, hgv⟩ := level_difference_bounds (by positivity)
        hlt hc hf hs (r / D ^ k) (hlev k)
      obtain ⟨w, hwc, hw, hwb⟩ := hsmall k x r (t * B ^ (k + 1)) (T (k + 1) - T k)
        hr (by positivity) hgc hg hgh hgs hgv
      have hadd := ordinary_supersolution_max_add_rhs (by omega) hl hlL hv hw
        (hT k).neg.continuousOn hgc.neg.continuousOn
      have he : -(T k) + -(T (k + 1) - T k) = -(T (k + 1)) := by abel
      rw [he] at hadd
      refine ⟨v + w, hvc.add hwc, hadd, ?_⟩
      intro y hy
      obtain ⟨hv₀, hv₁⟩ := hvb y hy
      obtain ⟨hw₀, hw₁⟩ := hwb y hy
      have hwb' := hw₁.trans (level_bound_le_geometric (r := r) hK hD hB hBD ht k)
      have hP : P (k + 1) = P k + C₁ * (3 / 4) ^ k := by
        unfold P
        rw [Finset.sum_range_succ, mul_add, add_assoc]
      refine ⟨add_nonneg hv₀ hw₀, (add_le_add hv₁ hwb').trans_eq ?_⟩
      rw [hP, add_mul (P k) _ _, add_mul (P k * r ^ 2) _ _]
  have hk : HasCompactSupport f :=
    (isCompact_closedBall x _).of_isClosed_subset (isClosed_tsupport _) hs
  obtain ⟨A, hA⟩ := hc.bddAbove_range_of_hasCompactSupport hk
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (A / t) hB
  have he : T k = f := by
    funext y
    exact min_eq_left ((hA (mem_range_self y)).trans ((div_lt_iff₀' ht).mp hk).le)
  have hsum : (∑ i ∈ Finset.range k, (3 / 4 : ℝ) ^ i) ≤ 4 := by
    linarith only [geom_sum_mul (3 / 4 : ℝ) k, pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) k]
  obtain ⟨v, hvc, hv, hvb⟩ := hmaj k
  rw [he] at hv
  refine ⟨v, hvc, hv, fun y hy => ⟨(hvb y hy).1, (hvb y hy).2.trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (add_le_add_right (mul_le_mul_of_nonneg_left hsum hC₁.le) C₀) (sq_nonneg _)) ht.le

/-- The level-set ABP estimate, with zero upper boundary data on the smaller ball. -/
theorem exists_pucci_abp_of_levels (hn : 2 ≤ n) (hl : 0 < l) (hlL : l ≤ L) :
    ∃ D : ℝ, 2 ≤ D ∧ ∃ C : ℝ, 0 < C ∧
      ∀ B : ℝ, 1 < B → B ≤ (3 / 2) * D →
      ∀ (x : Point n) (r t : ℝ) (f : Point n → ℝ), 0 < r → 0 < t →
      Continuous f → (∀ y, 0 ≤ f y) → tsupport f ⊆ closedBall x (2 * r) →
      (∀ k : ℕ, volume.real {y | t * B ^ k ≤ f y} ≤
        (r / D ^ k) ^ n * volume.real (ball (0 : Point n) 1)) →
      ∀ u : Point n → ℝ, ContinuousOn u (closedBall x r) →
      ordinary_subsolution_rhs (pucci L l) (ball x r) u (-f) →
      (∀ y ∈ frontier (ball x r), u y ≤ 0) →
      ∀ y ∈ closedBall x r, u y ≤ C * r ^ 2 * t := by
  obtain ⟨D, hD, C, hC, hmaj⟩ := exists_pucci_majorant_of_levels hn hl hlL
  refine ⟨D, hD, C, hC, ?_⟩
  intro B hB hBD x r t f hr ht hc hf hs hlev u huc hu hb
  obtain ⟨v, hvc, hv, hvb⟩ := hmaj B hB hBD x r t f hr ht hc hf hs hlev
  have hsub : closedBall x r ⊆ ball x (4 * r) :=
    closedBall_subset_ball (by linarith only [hr])
  have hsub' := hsub.trans ball_subset_closedBall
  have hv' : ordinary_supersolution_rhs (pucci L l) (ball x r) v (-f) := by
    refine ⟨isOpen_ball, hv.2.1.mono (ball_subset_closedBall.trans hsub), ?_⟩
    intro y hy w hw H hH hm
    exact hv.2.2 y (hsub (ball_subset_closedBall hy)) w hw H hH
      ((hm.isLocalMin (isOpen_ball.mem_nhds hy)).isLocalMinOn _)
  have hcl := closure_ball x hr.ne'
  have hk : IsCompact (closure (ball x r)) := by rw [hcl]; exact isCompact_closedBall _ _
  have hbd (y) (hy : y ∈ frontier (ball x r)) : u y ≤ v y := by
    have hy' := frontier_subset_closure hy
    rw [hcl] at hy'
    exact (hb y hy).trans (hvb y (hsub' hy')).1
  have hle := ordinary_rhs_comparison (by omega) hl hlL (in_family_pucci_max hl hlL).1
    hk hu hv' hc.neg.continuousOn hc.neg.continuousOn
    (by rwa [hcl] : ContinuousOn u (closure (ball x r)))
    (by rw [hcl]; exact hvc.mono hsub' : ContinuousOn v (closure (ball x r)))
    (fun _ _ => le_rfl) hbd
  rw [hcl] at hle
  exact fun y hy => (hle y hy).trans (hvb y (hsub' hy)).2

end EndpointFN.Foundation

end
