module

public import EndpointFN.Frozen.Point
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UrysohnsLemma

/-! # Majorizing Lᵖ data by a series of continuous functions

Approximate the zero extension of the data and localize with a single
cutoff. Hölder controls the errors in both Lᵖ and Lⁿ, including p = n.
Absolute successive differences of the approximants give the majorant.
-/

public section

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace EndpointFN.Foundation

variable {n : ℕ} {P r : ℝ≥0∞} {B : Point n → ℝ}

private theorem exists_continuous_small_errors (hr : 0 < r) (hrP : r ≤ P)
    (hP : P ≠ ∞) (hB : MemLp B P volume) (hBc : HasCompactSupport B)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : ℕ → Point n → ℝ, (∀ k, Continuous (g k)) ∧
      (∀ k, HasCompactSupport (g k)) ∧
      tsum (fun k => eLpNorm (B - g k) P volume) < ε ∧
      tsum (fun k => eLpNorm (B - g k) r volume) < ε := by
  obtain ⟨χ, hχ, _, hχc, _⟩ := exists_continuous_one_zero_of_isCompact
    (show IsCompact (tsupport B) from hBc) isClosed_empty (disjoint_empty _)
  have hχB : (⇑χ • B) = B := by
    funext x
    change χ x • B x = B x
    by_cases hx : x ∈ tsupport B
    · rw [show χ x = 1 from hχ hx, one_smul]
    · rw [image_eq_zero_of_notMem_tsupport hx, smul_zero]
  let q := (r⁻¹ - P⁻¹)⁻¹
  have : ENNReal.HolderTriple q P r := by
    constructor
    dsimp only [q]
    rw [inv_inv, tsub_add_cancel_of_le (ENNReal.inv_le_inv.mpr hrP)]
  have hχm (a : ℝ≥0∞) : MemLp χ a volume :=
    χ.continuous.memLp_of_hasCompactSupport hχc
  let C := eLpNorm χ ∞ volume + eLpNorm χ q volume
  have hC : C ≠ ∞ := ENNReal.add_ne_top.mpr
    ⟨(hχm ∞).eLpNorm_ne_top, (hχm q).eLpNorm_ne_top⟩
  obtain ⟨δ, hd, hs⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable hε
    (fun _ : ℕ => C) (fun _ => hC)
  choose u _ he hu _ using fun k =>
    hB.exists_hasCompactSupport_eLpNorm_sub_le hP (ENNReal.coe_pos.mpr (hd k)).ne'
  let g (k : ℕ) := ⇑χ • u k
  have herr (k : ℕ) : B - g k = ⇑χ • (B - u k) := by
    rw [smul_sub, hχB]
  refine ⟨g, fun k => χ.continuous.smul (hu k), fun _ => hχc.smul_right, ?_, ?_⟩
  · refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun k => ?_) hs
    rw [herr]
    exact (eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm_of_pos P (hr.trans_le hrP)).trans
      (mul_le_mul' le_self_add (he k))
  · refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun k => ?_) hs
    rw [herr]
    exact (eLpNorm_smul_le_mul_eLpNorm_of_pos (p := q) (q := P) hr).trans
      (mul_le_mul' le_add_self (he k))

private theorem tsum_eLpNorm_increments_le (hr : 1 ≤ r) {g : ℕ → Point n → ℝ}
    (hc : ∀ k, Continuous (g k)) (hz : g 0 = 0) (B : Point n → ℝ) :
    tsum (fun k => eLpNorm (fun x => ‖g (k + 1) x - g k x‖) r volume) ≤
      eLpNorm B r volume + 2 * tsum (fun k => eLpNorm (B - g (k + 1)) r volume) := by
  let E (k : ℕ) := eLpNorm (B - g k) r volume
  have h (k : ℕ) : eLpNorm (fun x => ‖g (k + 1) x - g k x‖) r volume ≤
      E k + E (k + 1) := by
    have hm : AEStronglyMeasurable (g (k + 1) - g k) volume :=
      ((hc (k + 1)).sub (hc k)).aestronglyMeasurable
    change eLpNorm (fun x => ‖(g (k + 1) - g k) x‖) r volume ≤ _
    rw [eLpNorm_norm _ hm, ← sub_sub_sub_cancel_left (g k) (g (k + 1)) B]
    exact eLpNorm_sub_le hr
  refine (ENNReal.tsum_le_tsum h).trans ?_
  have hzE : E 0 = eLpNorm B r volume := by simp only [E, hz, sub_zero]
  rw [ENNReal.tsum_add, tsum_eq_zero_add' (f := E) ENNReal.summable, hzE, add_assoc, two_mul]

private theorem ae_le_tsum_increments (hr : 1 ≤ r) {g : ℕ → Point n → ℝ}
    (hz : g 0 = 0) (he : tsum (fun k => eLpNorm (B - g (k + 1)) r volume) ≠ ∞)
    (hs : tsum (fun k => eLpNorm (fun x => ‖g (k + 1) x - g k x‖) r volume) ≠ ∞) :
    ∀ᵐ x ∂volume, B x ≤ tsum (fun k => ‖g (k + 1) x - g k x‖) := by
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top
    (f := fun k => B - g (k + 1)) hr he,
    summable_norm_of_tsum_eLpNorm_ne_top (f := fun k x => ‖g (k + 1) x - g k x‖) hr hs]
    with x hx hy
  have ht : Tendsto (fun k => g (k + 1) x) atTop (𝓝 (B x)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp_rw [norm_sub_rev _ (B x)]
    exact hx.tendsto_atTop_zero
  have hf : Summable (fun k => ‖g (k + 1) x - g k x‖) := hy.of_norm
  apply le_of_tendsto ht
  refine Eventually.of_forall fun k => ?_
  have heq : (∑ j ∈ Finset.range (k + 1), (g (j + 1) x - g j x)) = g (k + 1) x := by
    rw [Finset.sum_range_sub (fun i => g i x), hz, Pi.zero_apply, sub_zero]
  exact heq.symm.le.trans ((Finset.sum_le_sum fun j _ => Real.le_norm_self _).trans
    (hf.sum_le_tsum _ fun _ _ => norm_nonneg _))

/-- Continuous nonnegative data majorize the prescribed source almost everywhere.
Both norm sums on the left are global. The right-hand side only uses the
unit-ball norm of the given representative. -/
theorem exists_continuous_barrier_data {p : ℝ} (hn : 2 ≤ n) (hp : (n : ℝ) ≤ p)
    {b : Point n → ℝ} (hb : MemLp b (ENNReal.ofReal p) (volume.restrict (ball 0 1))) :
    ∃ f : ℕ → Point n → ℝ, (∀ k, Continuous (f k)) ∧ (∀ k, HasCompactSupport (f k)) ∧
      (∀ k x, 0 ≤ f k x) ∧
      (∀ᵐ x ∂volume.restrict (ball 0 1), b x ≤ tsum (fun k => f k x)) ∧
      tsum (fun k => eLpNorm (f k) (ENNReal.ofReal p) volume) ≠ ∞ ∧
      tsum (fun k => eLpNorm (f k) n volume) ≤
        3 * eLpNorm b n (volume.restrict (ball 0 1)) := by
  have hn1 : 1 ≤ (n : ℝ≥0∞) := by exact_mod_cast (show 1 ≤ n by omega)
  have hp1 : (n : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hp
  have hfin : IsFiniteMeasure (volume.restrict (ball (0 : Point n) 1)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hbn := hb.mono_exponent hp1
  by_cases hz : eLpNorm b n (volume.restrict (ball 0 1)) = 0
  · have he := (eLpNorm_eq_zero_iff (zero_lt_one.trans_le hn1).ne').mp hz
    refine ⟨fun _ _ => 0, fun _ => continuous_const, fun _ => HasCompactSupport.zero,
      fun _ _ => le_rfl, ?_, ?_, ?_⟩
    · filter_upwards [he] with x hx
      simp only [hx, Pi.zero_apply, tsum_zero, le_refl]
    · simp only [eLpNorm_fun_zero, tsum_zero, ENNReal.zero_ne_top, ne_eq, not_false_eq_true]
    · simp only [eLpNorm_fun_zero, tsum_zero, zero_le]
  let B := (ball (0 : Point n) 1).indicator b
  have hB : MemLp B (ENNReal.ofReal p) volume :=
    (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).mpr hb
  have hBc : HasCompactSupport B := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : Point n) 1)
    exact fun x hx => indicator_of_notMem (mt (fun h => ball_subset_closedBall h) hx) _
  have hBe : eLpNorm B n volume = eLpNorm b n (volume.restrict (ball 0 1)) :=
    eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet
  obtain ⟨u, hu, huc, heP, hen⟩ := exists_continuous_small_errors
    (zero_lt_one.trans_le hn1) hp1 ENNReal.ofReal_ne_top hB hBc hz
  let g (k : ℕ) : Point n → ℝ := Nat.casesOn k 0 u
  have hg0 : g 0 = 0 := rfl
  have hg (k : ℕ) : Continuous (g k) := by
    cases k with
    | zero => exact continuous_const
    | succ k => exact hu k
  have hgc (k : ℕ) : HasCompactSupport (g k) := by
    cases k with
    | zero => exact HasCompactSupport.zero
    | succ k => exact huc k
  let f (k : ℕ) (x : Point n) := ‖g (k + 1) x - g k x‖
  have hs : tsum (fun k => eLpNorm (f k) n volume) ≤
      3 * eLpNorm b n (volume.restrict (ball 0 1)) := by
    refine (tsum_eLpNorm_increments_le hn1 hg hg0 B).trans ?_
    rw [hBe, show (3 : ℝ≥0∞) = 1 + 2 by norm_num, add_mul, one_mul]
    exact add_le_add le_rfl (mul_le_mul_right hen.le 2)
  have hst := lt_of_le_of_lt hs (ENNReal.mul_lt_top (by norm_num) hbn.eLpNorm_lt_top)
  have hmajor : ∀ᵐ x ∂volume, B x ≤ tsum (fun k => f k x) :=
    ae_le_tsum_increments (g := g) hn1 hg0 hen.ne_top hst.ne
  refine ⟨f, fun k => ((hg (k + 1)).sub (hg k)).norm,
    fun k => ((hgc (k + 1)).sub (hgc k)).norm, fun _ _ => norm_nonneg _, ?_, ?_, hs⟩
  · filter_upwards [ae_restrict_of_ae hmajor,
      ae_restrict_mem (μ := volume) measurableSet_ball] with x hx hxb
    simpa only [B, indicator_of_mem hxb] using hx
  · refine ne_of_lt (lt_of_le_of_lt (tsum_eLpNorm_increments_le
      (hn1.trans hp1) hg hg0 B) ?_)
    exact ENNReal.add_lt_top.mpr ⟨hB.eLpNorm_lt_top,
      ENNReal.mul_lt_top (by norm_num) (heP.trans hbn.eLpNorm_lt_top)⟩

end EndpointFN.Foundation

end
