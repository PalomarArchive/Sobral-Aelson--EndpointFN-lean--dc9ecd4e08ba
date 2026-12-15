module

public import EndpointFN.Frozen.Point
import EndpointFN.Foundation.SourceAverages
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # A subcritical exponent for source redistribution -/

public section

open MeasureTheory Filter Set Metric
open scoped Topology

namespace EndpointFN.Foundation

variable {n : ℕ} {q D B t r : ℝ} {f : Point n → ℝ}

/-- Strict gain at n leaves room to choose a smaller real exponent. -/
theorem exists_subcritical_exponent (hn : 2 ≤ n) (hD : 2 ≤ D) :
    ∃ q : ℝ, 1 < q ∧ q < n ∧ D^n ≤ (3/2*D)^q := by
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hpos : 0 < 3/2*D := by linarith
  have hpow : D ^ n < (3/2*D)^(n:ℝ) := by
    rw [Real.rpow_natCast]
    exact pow_lt_pow_left₀ (by linarith) (by linarith) (by omega)
  have h : ∀ᶠ z : ℝ in 𝓝 (n:ℝ), 1 < z ∧ D ^ n < (3/2*D)^z :=
    (eventually_gt_nhds hn').and ((Real.continuousAt_const_rpow hpos.ne').eventually
      (lt_mem_nhds hpow))
  obtain ⟨q,hqn,hq,hb⟩ := h.exists_lt
  exact ⟨q,hq,hqn,hb.le⟩

/-- The integrable function need only dominate the q-th power of f.
This allows a cutoff between the ball of the equation and the larger ball
used to measure the original source. -/
theorem source_levels_of_subcritical_bound (hq : 0 < q) (hD : 0 < D) (hB : 0 < B)
    (hDB : D^n ≤ B^q) (ht : 0 < t)
    (hc : Continuous f) (hk : HasCompactSupport f)
    {G : Point n → ℝ} (hG : Integrable G) (hpos : ∀ y, 0 ≤ G y)
    (hle : ∀ y, f y ^ q ≤ G y)
    (havg : (∫ y, G y) ≤ t^q * (r^n * volume.real (ball (0 : Point n) 1))) (k : ℕ) :
    volume.real {y | t * B ^ k ≤ f y} ≤
      (r / D ^ k) ^ n * volume.real (ball (0 : Point n) 1) := by
  let S := {y | t * B ^ k ≤ f y}
  have htk : 0 < t * B^k := by positivity
  have hks := compact_level_set_of_pos hc hk htk
  have hm : MeasurableSet S := hks.measurableSet
  have hle' : volume.real S * (t*B^k)^q ≤ ∫ y, G y := by
    rw [← smul_eq_mul, ← setIntegral_const, ← integral_indicator hm]
    refine integral_mono_of_nonneg (Eventually.of_forall
      (indicator_nonneg (fun _ _ => Real.rpow_nonneg htk.le q))) hG ?_
    filter_upwards with y
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy]
      exact (Real.rpow_le_rpow htk.le hy hq.le).trans (hle y)
    · rw [indicator_of_notMem hy]
      exact hpos y
  have ht' : t^q * (D^k)^n ≤ (t*B^k)^q := by
    rw [Real.mul_rpow ht.le (by positivity), ← Real.rpow_natCast_mul hB.le,
      mul_comm (k:ℝ), Real.rpow_mul_natCast hB.le, ← pow_mul, mul_comm k, pow_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hDB _) (by positivity)
  rw [div_pow,div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity : 0 < (D^k)^n)).mpr
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos ht q)
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left ht' measureReal_nonneg).trans (hle'.trans havg)

end EndpointFN.Foundation
end
