module

public import EndpointFN.Foundation.WeakSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Choosing a good geometric scale with finite p-th moment

Summing the weighted recurrence controls the cost of all exceptional
levels. At a point that pays a finite total cost, the first scale not in
the exceptional set is bounded by the p-th root of that cost, with the
initial scale included separately.
-/

public section

open Set Filter MeasureTheory Metric
open scoped ENNReal

namespace EndpointFN.Foundation

variable {n : ℕ} {A M p ε : ℝ}

private theorem sum_absorbed {a h : ℕ → ℝ} {B : ℝ}
    (hB : 0 < B) (ha : ∀ k, 0 ≤ a k) (hh : ∀ k, 0 ≤ h k) (hs : Summable h)
    (hr : ∀ k, a (k + 1) ≤ (1 / 2) * a k + B * h k) :
    Summable a ∧ tsum a ≤ 2 * (a 0 + B * tsum h) := by
  have hle (N : ℕ) : ∑ k ∈ Finset.range N, a k ≤ 2 * (a 0 + B * tsum h) := by
    have he := Finset.sum_le_sum (s := Finset.range N) fun k _ => hr k
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at he
    have hc := Finset.sum_range_succ' a N
    rw [Finset.sum_range_succ] at hc
    have hd := mul_le_mul_of_nonneg_left (hs.sum_le_tsum (Finset.range N) (fun k _ => hh k)) hB.le
    linarith only [he, hc, hd, ha N]
  exact ⟨summable_of_sum_range_le ha hle, Real.tsum_le_of_sum_range_le ha hle⟩

/-- Absorb the bad-set contribution even at the threshold ε Aᵖ = 1/2. -/
theorem weighted_level_recurrence (hA : 1 < A) (hM : 0 < M)
    {β γ : ℕ → ℝ} (hb : ∀ k, 0 ≤ β k) (hg : ∀ k, 0 ≤ γ k)
    (hsmall : ε * A ^ p ≤ 1 / 2)
    (hr : ∀ k, β (k + 1) ≤ ε * β k + γ k)
    (hs : Summable (fun k => (A ^ k * M) ^ p * γ k)) :
    Summable (fun k => (A ^ k * M) ^ p * β k) ∧
    tsum (fun k => (A ^ k * M) ^ p * β k) ≤
      2 * (M ^ p * β 0 + A ^ p * tsum (fun k => (A ^ k * M) ^ p * γ k)) := by
  let t (k : ℕ) := A ^ k * M
  have hA0 := zero_lt_one.trans hA
  have ht (k : ℕ) : 0 < t k := mul_pos (pow_pos hA0 _) hM
  have hrec (k : ℕ) : t (k + 1) ^ p * β (k + 1) ≤
      (1 / 2) * (t k ^ p * β k) + A ^ p * (t k ^ p * γ k) := by
    have he : t (k + 1) = A * t k := by simp only [t, pow_succ', mul_assoc]
    refine (mul_le_mul_of_nonneg_left (hr k) (Real.rpow_nonneg (ht (k + 1)).le p)).trans ?_
    rw [he, Real.mul_rpow hA0.le (ht k).le, mul_add, mul_assoc (A ^ p) (t k ^ p) (γ k)]
    apply add_le_add_left
    calc
      _ = (ε * A ^ p) * (t k ^ p * β k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (mul_nonneg (Real.rpow_nonneg (ht k).le _) (hb k))
  have h := sum_absorbed (a := fun k => t k ^ p * β k) (h := fun k => t k ^ p * γ k)
    (Real.rpow_pos_of_pos hA0 p)
    (fun k => mul_nonneg (Real.rpow_nonneg (ht k).le _) (hb k))
    (fun k => mul_nonneg (Real.rpow_nonneg (ht k).le _) (hg k)) hs hrec
  simpa only [t, pow_zero, one_mul] using h

private theorem integrable_sum_of_nonnegative {u : ℕ → Point n → ℝ}
    (hi : ∀ k, Integrable (u k)) (hu : ∀ k x, 0 ≤ u k x)
    (hs : Summable (fun k => ∫ x, u k x)) :
    Integrable (fun x => tsum (fun k => u k x)) ∧
    (∫ x, tsum (fun k => u k x)) = tsum (fun k => ∫ x, u k x) ∧
    ∀ᵐ x ∂volume, Summable (fun k => u k x) := by
  have he (k : ℕ) : eLpNorm (u k) (ENNReal.ofReal 1) volume = ENNReal.ofReal (∫ x, u k x) := by
    rw [ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_enorm (hi k).aestronglyMeasurable,
      ofReal_integral_eq_lintegral_ofReal (hi k) (Eventually.of_forall (hu k))]
    exact lintegral_congr fun x => Real.enorm_of_nonneg (hu k x)
  have hsum : tsum (fun k => eLpNorm (u k) (ENNReal.ofReal 1) volume) ≠ ∞ := by
    simp_rw [he]
    exact hs.tsum_ofReal_ne_top
  have hm := memLp_tsum_of_tsum_eLpNorm le_rfl hsum
  rw [ENNReal.ofReal_one, memLp_one_iff_integrable] at hm
  refine ⟨hm, (integral_tsum_of_summable_integral_norm hi ?_).symm, ?_⟩
  · simp_rw [Real.norm_of_nonneg (hu _ _)]
    exact hs
  · filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top
      (ENNReal.one_le_ofReal.mpr le_rfl) hsum] with x hx using hx.of_norm

/-- Exceptional sets need not be nested. The p-th moment is measured on U,
and all costs for the exceptional sets are measured on the ambient space. -/
theorem exists_scale_of_summable_levels (hA : 1 < A) (hM : 0 < M) (hp : 0 < p)
    {U : Set (Point n)} (hU : volume U ≠ ∞) {E : ℕ → Set (Point n)}
    (he : ∀ k, MeasurableSet (E k)) (hfin : ∀ k, volume (E k) ≠ ∞)
    (hs : Summable (fun k => (A ^ (k + 1) * M) ^ p * volume.real (E k))) :
    ∃ F : Point n → ℝ, Measurable F ∧ (∀ x, M ≤ F x) ∧
      IntegrableOn (fun x => F x ^ p) U ∧
      (∫ x in U, F x ^ p) ≤ M ^ p * volume.real U +
        tsum (fun k => (A ^ (k + 1) * M) ^ p * volume.real (E k)) ∧
      ∀ᵐ x ∂volume, ∃ k : ℕ, x ∉ E k ∧ A ^ k * M ≤ F x := by
  let t (k : ℕ) := A ^ k * M
  let u (k : ℕ) := (E k).indicator (fun _ => t (k + 1) ^ p)
  have ht (k : ℕ) : 0 < t k := mul_pos (pow_pos (zero_lt_one.trans hA) _) hM
  have hu (k : ℕ) (x : Point n) : 0 ≤ u k x :=
    indicator_nonneg (fun _ _ => Real.rpow_nonneg (ht (k + 1)).le _) x
  have hum (k : ℕ) : Measurable (u k) := measurable_const.indicator (he k)
  have hui (k : ℕ) : Integrable (u k) :=
    (integrable_indicator_iff (he k)).mpr (integrableOn_const (hfin k))
  have heq (k : ℕ) : (∫ x, u k x) = t (k + 1) ^ p * volume.real (E k) := by
    unfold u
    rw [integral_indicator (he k), setIntegral_const, smul_eq_mul, mul_comm]
  have hsu : Summable (fun k => ∫ x, u k x) := by simp_rw [heq]; exact hs
  obtain ⟨hi, hint, hsum⟩ := integrable_sum_of_nonnegative hui hu hsu
  let G (x : Point n) := tsum (fun k => u k x)
  let F (x : Point n) := (M ^ p + G x) ^ p⁻¹
  have hg (x : Point n) : 0 ≤ G x := tsum_nonneg (fun k => hu k x)
  have hm := Real.rpow_pos_of_pos hM p
  have hF (x : Point n) : M ≤ F x := by
    refine (Real.rpow_rpow_inv hM.le hp.ne').symm.le.trans ?_
    exact Real.rpow_le_rpow hm.le (le_add_of_nonneg_right (hg x)) (inv_pos.mpr hp).le
  have hFe : (fun x => F x ^ p) = fun x => M ^ p + G x :=
    funext fun x => Real.rpow_inv_rpow (add_nonneg hm.le (hg x)) hp.ne'
  have hmi : Integrable (fun _ => M ^ p) (volume.restrict U) := integrableOn_const hU
  refine ⟨F, (measurable_const.add (Measurable.tsum hum)).pow_const _, hF, ?_, ?_, ?_⟩
  · rw [hFe]
    exact hmi.add hi.integrableOn
  · change (∫ x in U, (fun y => F y ^ p) x) ≤ _
    rw [hFe, integral_add hmi hi.integrableOn, setIntegral_const, smul_eq_mul, mul_comm]
    apply add_le_add_right
    refine (setIntegral_le_integral hi (Eventually.of_forall hg)).trans_eq ?_
    rw [hint]
    exact tsum_congr heq
  · filter_upwards [hsum] with x hx
    by_contra! hn
    have hle (k : ℕ) : t k ≤ F x := by
      induction k with
      | zero => simpa only [t, pow_zero, one_mul] using hF x
      | succ k ih =>
        have hxk : x ∈ E k := by
          by_contra h
          exact (hn k h).not_ge ih
        have hb := hx.le_tsum k (fun i _ => hu i x)
        rw [show u k x = t (k + 1) ^ p from indicator_of_mem hxk _] at hb
        refine (Real.rpow_rpow_inv (ht (k + 1)).le hp.ne').symm.le.trans ?_
        exact Real.rpow_le_rpow (Real.rpow_nonneg (ht (k + 1)).le _)
          (hb.trans (le_add_of_nonneg_left hm.le)) (inv_pos.mpr hp).le
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (F x / M) hA
    exact ((div_lt_iff₀ hM).mp hk).not_ge (hle k)

end EndpointFN.Foundation

end
