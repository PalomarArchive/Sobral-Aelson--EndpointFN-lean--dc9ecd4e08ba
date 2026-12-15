module

public import EndpointFN.Foundation.MaximalCover
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Strong bounds for the geometric levels of the maximal function

Inner regularity upgrades the compact Vitali estimate to the whole open
level set. Discarding the part of the integrand below half of the threshold
leaves a geometric sum bounded by the p-th power at each point.
-/

public section

open Set Filter MeasureTheory Metric
open scoped ENNReal

namespace EndpointFN.Foundation

variable {n : ℕ} {f : Point n → ℝ} {a p q A M δ : ℝ}

/-- Global weak (1,1) estimate, including finiteness of the level set. -/
theorem high_average_bound (hi : Integrable f) (hf : ∀ y, 0 ≤ f y) (ha : 0 < a) :
    volume (high_average f a) ≠ ∞ ∧
    a * volume.real (high_average f a) ≤ 4 ^ n * ∫ y, f y := by
  let C := (4 ^ n * ∫ y, f y) / a
  have hc : 0 ≤ C := div_nonneg (mul_nonneg (by positivity) (integral_nonneg hf)) ha.le
  have h : volume (high_average f a) ≤ ENNReal.ofReal C := by
    rw [(isOpen_high_average f a).measure_eq_iSup_isCompact volume]
    refine iSup_le fun K => iSup_le fun hs => iSup_le fun hk => ?_
    have hb := compact_high_average_bound hi hf ha hk hs
    have hkC : volume.real K ≤ C := (le_div_iff₀' ha).mpr hb
    exact (ENNReal.ofReal_toReal hk.measure_ne_top).symm.le.trans
      (ENNReal.ofReal_le_ofReal hkC)
  refine ⟨(lt_of_le_of_lt h ENNReal.ofReal_lt_top).ne, (le_div_iff₀' ha).mp ?_⟩
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal hc] at he
  exact he

private theorem high_average_truncate (hi : Integrable f) (hf : ∀ y, 0 ≤ f y)
    (hm : MeasurableSet {y | a / 2 < f y}) (ha : 0 < a) :
    a / 2 * volume.real (high_average f a) ≤
      4 ^ n * ∫ y, {z | a / 2 < f z}.indicator f y := by
  let g := {z | a / 2 < f z}.indicator f
  have hgi : Integrable g := hi.indicator hm
  have hg (y : Point n) : 0 ≤ g y := indicator_nonneg (fun z _ => hf z) y
  have hsmall (y : Point n) : f y ≤ a / 2 + g y := by
    by_cases h : y ∈ {z | a / 2 < f z}
    · rw [show g y = f y from indicator_of_mem h f]
      exact le_add_of_nonneg_left (half_pos ha).le
    · rw [show g y = 0 from indicator_of_notMem h f, add_zero]
      exact le_of_not_gt h
  have hs : high_average f a ⊆ high_average g (a / 2) := by
    refine iUnion₂_subset fun i h => ball_subset_high_average h.1 ?_
    let S := ball i.1 i.2
    have : IsFiniteMeasure (volume.restrict S) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    have hgS : Integrable g (volume.restrict S) := hgi.integrableOn
    have hb : a * volume.real S < ∫ y in S, (a / 2 + g y) :=
      h.2.trans_le (integral_mono hi.integrableOn ((integrable_const _).add hgS) hsmall)
    rw [integral_add (integrable_const _) hgS, setIntegral_const, smul_eq_mul] at hb
    change a / 2 * volume.real S < ∫ y in S, g y
    linarith only [hb]
  obtain ⟨hfin, hb⟩ := high_average_bound hgi hg (half_pos ha)
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hs hfin) (half_pos ha).le).trans hb

private theorem truncated_geometric_sum_le {s w : ℕ → ℝ} {B D : ℝ}
    (hB : 1 < B) (hD : 0 ≤ D) (hw : 0 ≤ w 0)
    (hr : ∀ k, w (k + 1) = B * w k)
    (hs : ∀ k, s k ≤ w k) (ht : ∀ k, s k ≠ 0 → w k ≤ D) (N : ℕ) :
    ∑ k ∈ Finset.range N, s k ≤ B / (B - 1) * D := by
  have hB0 := zero_lt_one.trans hB
  have hd := sub_pos.mpr hB
  induction N with
  | zero =>
    rw [Finset.sum_range_zero]
    exact mul_nonneg (div_nonneg hB0.le hd.le) hD
  | succ N ih =>
    by_cases hN : s N = 0
    · rw [Finset.sum_range_succ, hN, add_zero]
      exact ih
    refine (Finset.sum_le_sum (s := Finset.range (N + 1)) fun i _ => hs i).trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀' hd, Finset.mul_sum]
    have he (i : ℕ) : (B - 1) * w i = w (i + 1) - w i := by
      rw [hr, sub_mul, one_mul]
    simp_rw [he]
    rw [Finset.sum_range_sub, hr N]
    exact (sub_le_self _ hw).trans (mul_le_mul_of_nonneg_left (ht N hN) hB0.le)

private theorem rpow_bound_of_level {b t y : ℝ}
    (hq : 0 < q) (hp : q < p) (hb : 0 < b) (ht : 0 < t) (hy : 0 ≤ y)
    (h : b * t ^ q < y ^ q) :
    t ^ (p - q) * y ^ q ≤ (b⁻¹) ^ ((p - q) / q) * y ^ p := by
  have hd := sub_pos.mpr hp
  have hle : t ^ q ≤ b⁻¹ * y ^ q := (le_inv_mul_iff₀ hb).mpr h.le
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg ht.le _) hle (div_pos hd hq).le
  rw [Real.mul_rpow (inv_nonneg.mpr hb.le) (Real.rpow_nonneg hy _),
    ← Real.rpow_mul ht.le, ← Real.rpow_mul hy, mul_div_cancel₀ _ hq.ne'] at hpow
  refine (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hy q)).trans_eq ?_
  rw [mul_assoc, ← Real.rpow_add_of_nonneg hy hd.le hq.le, sub_add_cancel]

private theorem weighted_high_average_bound {t : ℝ} (hδ : 0 < δ) (ht : 0 < t)
    (hc : Continuous f) (hi : Integrable f) (hf : ∀ y, 0 ≤ f y) :
    t ^ p * volume.real (high_average f ((δ * t) ^ q)) ≤
      (4 ^ n / (δ ^ q / 2)) *
        ∫ x, t ^ (p - q) * {y | (δ ^ q / 2) * t ^ q < f y}.indicator f x := by
  let b := δ ^ q / 2
  have hb : 0 < b := half_pos (Real.rpow_pos_of_pos hδ _)
  have hm : MeasurableSet {y | (δ * t) ^ q / 2 < f y} :=
    isOpen_lt continuous_const hc |>.measurableSet
  have hw := high_average_truncate hi hf hm (Real.rpow_pos_of_pos (mul_pos hδ ht) q)
  have he : (δ * t) ^ q / 2 = b * t ^ q := by
    rw [Real.mul_rpow hδ.le ht.le, ← div_mul_eq_mul_div]
  rw [he] at hw
  rw [integral_const_mul]
  apply (mul_le_mul_iff_right₀ hb).mp
  rw [← mul_assoc b ((4 : ℝ) ^ n / (δ ^ q / 2)),
    show b * (4 ^ n / (δ ^ q / 2)) = 4 ^ n from mul_div_cancel₀ _ hb.ne',
    mul_left_comm ((4 : ℝ) ^ n)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (Real.rpow_nonneg ht.le (p - q)))
  rw [← mul_assoc (t ^ (p - q)), mul_left_comm (t ^ (p - q)),
    ← Real.rpow_add ht, sub_add_cancel, mul_assoc]

/-- The high-average sets at the scales AᵏM have a summable p-th moment.
The same constant works for all positive initial scales M and all
nonnegative compactly supported continuous functions. -/
theorem high_average_power_series (n : ℕ) (hq : 0 < q) (hp : q < p)
    (hδ : 0 < δ) (hA : 1 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℝ), 0 < M → ∀ f : Point n → ℝ, Continuous f →
      HasCompactSupport f → (∀ x, 0 ≤ f x) →
      Summable (fun k : ℕ => (A ^ k * M) ^ p *
        volume.real (high_average (fun x => f x ^ q) ((δ * (A ^ k * M)) ^ q))) ∧
      tsum (fun k : ℕ => (A ^ k * M) ^ p *
        volume.real (high_average (fun x => f x ^ q) ((δ * (A ^ k * M)) ^ q))) ≤
        C * ∫ x, f x ^ p := by
  let b := δ ^ q / 2
  let B := A ^ (p - q)
  let E := 4 ^ n / b
  let D := B / (B - 1) * (b⁻¹) ^ ((p - q) / q)
  have hb : 0 < b := half_pos (Real.rpow_pos_of_pos hδ _)
  have hA0 := zero_lt_one.trans hA
  have hB : 1 < B := Real.one_lt_rpow hA (sub_pos.mpr hp)
  have hB0 := zero_lt_one.trans hB
  have hd := sub_pos.mpr hB
  have hE : 0 < E := div_pos (by positivity) hb
  have hD : 0 < D := mul_pos (div_pos hB0 hd) (Real.rpow_pos_of_pos (inv_pos.mpr hb) _)
  refine ⟨E * D, mul_pos hE hD, ?_⟩
  intro M hM f hc hs hf
  let g (x : Point n) := f x ^ q
  have hg (y : Point n) : 0 ≤ g y := Real.rpow_nonneg (hf y) _
  have hgc : Continuous g := hc.rpow_const (fun _ => Or.inr hq.le)
  have hgi : Integrable g := hgc.integrable_of_hasCompactSupport (hs.rpow_const hq.ne')
  have hfi : Integrable (fun x => f x ^ p) :=
    (hc.rpow_const fun _ => Or.inr (hq.trans hp).le).integrable_of_hasCompactSupport
      (hs.rpow_const (hq.trans hp).ne')
  let t (k : ℕ) := A ^ k * M
  have ht (k : ℕ) : 0 < t k := mul_pos (pow_pos hA0 _) hM
  let S (k : ℕ) := {y | b * (t k) ^ q < g y}
  let u (k : ℕ) (x : Point n) := (t k) ^ (p - q) * (S k).indicator g x
  let a (k : ℕ) := (t k) ^ p * volume.real (high_average g ((δ * t k) ^ q))
  have hnn (k : ℕ) : 0 ≤ a k :=
    mul_nonneg (Real.rpow_nonneg (ht k).le _) measureReal_nonneg
  have hui (k : ℕ) : Integrable (u k) :=
    (hgi.indicator (isOpen_lt continuous_const hgc).measurableSet).const_mul _
  have ha (k : ℕ) : a k ≤ E * ∫ x, u k x :=
    weighted_high_average_bound hδ (ht k) hgc hgi hg
  have hpoint (x : Point n) (N : ℕ) : ∑ k ∈ Finset.range N, u k x ≤ D * f x ^ p := by
    let w (k : ℕ) := (t k) ^ (p - q) * g x
    have hw (k : ℕ) : w (k + 1) = B * w k := by
      have hstep : t (k + 1) = A * t k := by simp only [t, pow_succ', mul_assoc]
      dsimp only [w]
      rw [hstep, Real.mul_rpow hA0.le (ht k).le, mul_assoc]
    rw [show D = B / (B - 1) * (b⁻¹) ^ ((p - q) / q) from rfl, mul_assoc]
    refine truncated_geometric_sum_le (w := w) hB
      (mul_nonneg (Real.rpow_nonneg (inv_nonneg.mpr hb.le) _) (Real.rpow_nonneg (hf x) _))
      (mul_nonneg (Real.rpow_nonneg (ht 0).le _) (hg x)) hw ?_ ?_ N
    · intro k
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (ht k).le (p - q))
      by_cases h : x ∈ S k
      · exact (indicator_of_mem h g).le
      · rw [indicator_of_notMem h]
        exact hg x
    · intro k hk
      apply rpow_bound_of_level hq hp hb (ht k) (hf x)
      change x ∈ S k
      by_contra hx
      exact hk (by simp only [u, indicator_of_notMem hx, mul_zero])
  have hpart (N : ℕ) : ∑ k ∈ Finset.range N, a k ≤ E * D * ∫ x, f x ^ p := by
    calc
      _ ≤ ∑ k ∈ Finset.range N, E * ∫ x, u k x := Finset.sum_le_sum (fun k _ => ha k)
      _ = E * ∫ x, ∑ k ∈ Finset.range N, u k x := by
        rw [← Finset.mul_sum, integral_finsetSum _ (fun k _ => hui k)]
      _ ≤ E * ∫ x, D * f x ^ p :=
        mul_le_mul_of_nonneg_left (integral_mono
          (integrable_finsetSum _ (fun k _ => hui k)) (hfi.const_mul D) (fun x => hpoint x N))
          hE.le
      _ = _ := by rw [integral_const_mul, mul_assoc E D]
  exact ⟨summable_of_sum_range_le hnn hpart, Real.tsum_le_of_sum_range_le hnn hpart⟩

end EndpointFN.Foundation

end
