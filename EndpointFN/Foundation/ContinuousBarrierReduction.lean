module

public import EndpointFN.Foundation.BarrierReduction
public import EndpointFN.Foundation.BarrierSeries
import EndpointFN.Foundation.BarrierApproximation
import EndpointFN.Foundation.ABPNorm

/-! # Reduction of the comparison estimate to continuous data

A common bound on the values and weak derivatives of continuous-data
barriers suffices for the full Lᵖ comparison estimate. The argument uses
the global norms of the continuous data only in this intermediate step.
-/

public section

open Set Filter MeasureTheory Metric
open scoped ENNReal

namespace EndpointFN.Foundation

variable {n : ℕ} {l L p K : ℝ}

/-- Uniform strong estimates for continuous compactly supported data imply
a nonnegative strong barrier for general data on the unit ball. -/
theorem strong_barrier_of_continuous (hn : 2 ≤ n) (hl : 0 < l) (hlL : l ≤ L)
    (hp : (n : ℝ) ≤ p) (hK : 0 < K)
    (hbar : ∀ b : Point n → ℝ, Continuous b → HasCompactSupport b → (∀ x, 0 ≤ b x) →
      ∃ (v : Point n → ℝ) (d : Fin n → Point n → ℝ) (H : Point n → Sym n),
        ContinuousOn v (closedBall 0 1) ∧
        (∀ x ∈ closedBall 0 1, 0 ≤ v x ∧ v x ≤ K * (eLpNorm b n volume).toReal) ∧
        (∀ i, weak_partial (ball 0 1) v (d i) i) ∧
        (∀ i j, weak_partial (ball 0 1) (d i) (fun x => (H x).val i j) j) ∧
        (∀ i, eLpNorm (d i) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤
          ENNReal.ofReal K * (eLpNorm b (ENNReal.ofReal p) volume + eLpNorm b n volume)) ∧
        (∀ i j, eLpNorm (fun x => (H x).val i j) (ENNReal.ofReal p)
          (volume.restrict (ball 0 1)) ≤
          ENNReal.ofReal K * (eLpNorm b (ENNReal.ofReal p) volume + eLpNorm b n volume)) ∧
        (∀ᵐ x ∂volume.restrict (ball 0 1), pucci L l (H x) ≤ -b x)) :
    ∀ b : Point n → ℝ, MemLp b (ENNReal.ofReal p) (volume.restrict (ball 0 1)) →
      (∀ᵐ x ∂volume.restrict (ball 0 1), 0 ≤ b x) →
      ∃ (v : Point n → ℝ) (H : Point n → Sym n), sobolev_test p (ball 0 1) v H ∧
        ContinuousOn v (closedBall 0 1) ∧ (∀ x ∈ closedBall 0 1, 0 ≤ v x) ∧
        (∀ᵐ x ∂volume.restrict (ball 0 1), pucci L l (H x) ≤ -b x) ∧
        ∀ x ∈ ball 0 1, v x ≤ K * 3 * (eLpNorm b n (volume.restrict (ball 0 1))).toReal := by
  intro b hb _
  obtain ⟨f, hfc, hfs, hf, hmajor, hsumP, hsumn⟩ := exists_continuous_barrier_data hn hp hb
  choose v d H hvc hv hd hH hed heH ha using fun k => hbar (f k) (hfc k) (hfs k) (hf k)
  have hfin : 3 * eLpNorm b n (volume.restrict (ball 0 1)) ≠ ∞ :=
    ENNReal.mul_ne_top (by norm_num) (memLp_and_eLpNorm_le_unitBall hn hp hb).1.eLpNorm_ne_top
  have hfn := (lt_of_le_of_lt hsumn hfin.lt_top).ne
  have hres : tsum (fun k => ENNReal.ofReal K *
      (eLpNorm (f k) (ENNReal.ofReal p) volume + eLpNorm (f k) n volume)) ≠ ∞ := by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_add]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hsumP, hfn⟩)
  have hp1 : 1 ≤ p := le_trans (by exact_mod_cast (show 1 ≤ n by omega)) hp
  refine strong_barrier_of_summable (v := v) (d := d) (H := H) (f := f) hp1 hl hlL
    (fun k => Eventually.of_forall (hf k)) hmajor ((ENNReal.summable_toReal hfn).mul_left K)
    hvc hv hd hH ?_ ?_ ha ?_
  · exact fun i => (lt_of_le_of_lt (ENNReal.tsum_le_tsum fun k => hed k i) hres.lt_top).ne
  · exact fun i j => (lt_of_le_of_lt (ENNReal.tsum_le_tsum fun k => heH k i j) hres.lt_top).ne
  · rw [tsum_mul_left, ← ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hfn), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hK.le
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] using ENNReal.toReal_mono hfin hsumn

end EndpointFN.Foundation

end
