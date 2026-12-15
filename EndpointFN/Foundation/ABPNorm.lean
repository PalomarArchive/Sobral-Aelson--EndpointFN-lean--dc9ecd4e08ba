module

public import EndpointFN.Frozen.Point
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Norm comparison on the unit ball

Lemma 3.1. The two pointwise bounds are explicit hypotheses here.
The passage from the dimension exponent to the datum exponent uses unnormalized
Lebesgue measure and keeps the exact power of the unit-ball volume.
-/

public section

open MeasureTheory Metric
open scoped ENNReal

namespace EndpointFN.Foundation

variable {n : ℕ} {p K : ℝ} {g w h : Point n → ℝ}

/-- On the unit ball, the finite-volume embedding includes the endpoint `p = n`. -/
theorem memLp_and_eLpNorm_le_unitBall (hn : 2 ≤ n) (hp : (n : ℝ) ≤ p)
    (hg : MemLp g (ENNReal.ofReal p) (volume.restrict (ball 0 1))) :
    MemLp g n (volume.restrict (ball 0 1)) ∧
      eLpNorm g n (volume.restrict (ball 0 1)) ≤
        volume (ball (0 : Point n) 1) ^ (1 / (n : ℝ) - 1 / p) *
          eLpNorm g (ENNReal.ofReal p) (volume.restrict (ball 0 1)) := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : Point n) 1)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hp₀ : 0 < p := (Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) hn)).trans_le hp
  have hnp : (n : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hp
  refine ⟨hg.mono_exponent hnp, ?_⟩
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hnp hg.aestronglyMeasurable
  rwa [Measure.restrict_apply_univ, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hp₀.le,
    mul_comm] at h

/-- At the dimension exponent the volume factor is exactly one. -/
theorem eLpNorm_unitBall_eq_of_eq_dimension (g : Point n → ℝ) (hp : p = n) :
    eLpNorm g n (volume.restrict (ball 0 1)) =
      volume (ball (0 : Point n) 1) ^ (1 / (n : ℝ) - 1 / p) *
        eLpNorm g (ENNReal.ofReal p) (volume.restrict (ball 0 1)) := by
  rw [hp, sub_self, ENNReal.rpow_zero, one_mul, ENNReal.ofReal_natCast]

/-- The nonnegative datum used in the two pointwise estimates has the same norm. -/
theorem memLp_abs_and_eLpNorm_eq_unitBall {q : ℝ≥0∞}
    (hg : MemLp g q (volume.restrict (ball 0 1))) :
    MemLp (fun x => |g x|) q (volume.restrict (ball 0 1)) ∧
      eLpNorm (fun x => |g x|) n (volume.restrict (ball 0 1)) =
        eLpNorm g n (volume.restrict (ball 0 1)) := by
  refine ⟨hg.abs, ?_⟩
  simpa only [Real.norm_eq_abs] using eLpNorm_norm (p := n) g hg.aestronglyMeasurable

/-- Combine both pointwise signs into the essential supremum of the difference. -/
theorem eLpNorm_sub_top_le_of_two_bounds (hK : 0 ≤ K)
    (hg : MemLp g n (volume.restrict (ball 0 1)))
    (hm : AEStronglyMeasurable (w - h) (volume.restrict (ball 0 1)))
    (hpos : ∀ x ∈ ball 0 1, w x - h x ≤ K * (eLpNorm g n (volume.restrict (ball 0 1))).toReal)
    (hneg : ∀ x ∈ ball 0 1, h x - w x ≤ K * (eLpNorm g n (volume.restrict (ball 0 1))).toReal) :
    eLpNorm (w - h) ⊤ (volume.restrict (ball 0 1)) ≤
      ENNReal.ofReal K * eLpNorm g n (volume.restrict (ball 0 1)) := by
  rw [eLpNorm_exponent_top hm]
  have ha : ∀ᵐ x ∂volume.restrict (ball 0 1),
      ‖(w - h) x‖ ≤ K * (eLpNorm g n (volume.restrict (ball 0 1))).toReal := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [Pi.sub_apply, Real.norm_eq_abs]
    exact abs_sub_le_iff.mpr ⟨hpos x hx, hneg x hx⟩
  have hb := eLpNormEssSup_le_of_ae_bound ha
  rwa [ENNReal.ofReal_mul hK, ENNReal.ofReal_toReal hg.eLpNorm_ne_top] at hb

end EndpointFN.Foundation

end
