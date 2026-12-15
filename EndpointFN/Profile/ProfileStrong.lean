module

public import EndpointFN.Profile.ProfileCompact
import EndpointFN.Profile.IteratedIntegral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.Ring

/-! # Strong membership for the iterated logarithmic source

Polar integration as in the radial criterion of §7 reduces the critical
power to the Jacobian factor 1/r. We integrate the scalar majorant on a
half-ball and then apply the local source bound only where it is known.
-/

public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace EndpointFN.Profile

variable {n : ℕ} {α p C δ m : ℝ}

/-- In polar coordinates the radial majorant to the power p has exactly the
integrand in the iterated logarithmic test after multiplying by the Jacobian. -/
theorem profile_iterated_majorant (hn : 2 ≤ n) (hp : 1 < p)
    (he : p * (1 - α) = (n : ℝ)) (m : ℝ) :
    MemLp (fun x : Point n =>
        let b := 1 + Real.log (1 / ‖x‖)
        ‖x‖ ^ (α - 1) * Real.log b ^ (m - 1) / b)
      (ENNReal.ofReal p) (volume.restrict (ball 0 (1 / 2))) := by
  have : NeZero n := ⟨by omega⟩
  let b := fun r : ℝ => 1 + Real.log (1 / r)
  let f := fun r : ℝ => r ^ (α - 1) * Real.log (b r) ^ (m - 1) / b r
  have hf : Measurable fun x : Point n => f ‖x‖ := by
    unfold f b
    fun_prop
  have hp₀ := zero_lt_one.trans hp
  change MemLp (fun x : Point n => f ‖x‖) _ _
  rw [← integrable_norm_rpow_iff hf.aestronglyMeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr hp₀) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp₀.le]
  apply (integrableOn_fun_norm_addHaar (volume : Measure (Point n))
    (r := 1 / 2) (f := fun r => ‖f r‖ ^ p)).mpr
  refine (integrableOn_congr_fun ?_ measurableSet_Ioo).mpr (profile_iterated_integral hp m)
  intro r hr
  have hr1 := hr.2.trans (by norm_num : (1 : ℝ) / 2 < 1)
  have hb : 1 < b r :=
    lt_add_of_pos_right 1 (Real.log_pos ((one_lt_div hr.1).mpr hr1))
  have hb₀ := zero_lt_one.trans hb
  have hl := Real.log_pos hb
  have hpos : 0 ≤ f r := by
    unfold f
    have := hr.1
    positivity
  have hdim : Module.finrank ℝ (Point n) = n := finrank_euclideanSpace_fin
  have hexp : ((n : ℝ) - 1) + (α - 1) * p = -1 := by
    rw [← he]
    ring
  dsimp only
  rw [hdim, smul_eq_mul, Real.norm_of_nonneg hpos]
  unfold f
  rw [Real.div_rpow (mul_nonneg (Real.rpow_nonneg hr.1.le _) (Real.rpow_nonneg hl.le _))
      hb₀.le, Real.mul_rpow (Real.rpow_nonneg hr.1.le _) (Real.rpow_nonneg hl.le _),
    ← Real.rpow_mul hr.1.le, ← Real.rpow_mul hl.le, ← Real.rpow_natCast,
    Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, ← mul_div_assoc, ← mul_assoc,
    ← Real.rpow_add hr.1, hexp, Real.rpow_neg_one, mul_comm (m - 1) p,
    inv_mul_eq_div, div_div]

/-- A local estimate near zero yields the required compact tests for every real m. -/
theorem profile_strong_source {k : Point n → ℝ} (hn : 2 ≤ n) (hp : 1 < p)
    (he : p * (1 - α) = (n : ℝ)) (hk : ContinuousOn k (ball 0 1 \ {0}))
    (hδ : 0 < δ)
    (hu : ∀ x ∈ ball 0 1 \ {0}, ‖x‖ < δ →
      let b := 1 + Real.log (1 / ‖x‖)
      |k x| ≤ C * ‖x‖ ^ (α - 1) * Real.log b ^ (m - 1) / b) :
    local_lp p (ball 0 1) k := by
  have : NeZero n := ⟨by omega⟩
  let R := min δ (1 / 2)
  have hR : 0 < R := lt_min hδ (by norm_num)
  have hs : ball (0 : Point n) R ⊆ ball 0 1 :=
    ball_subset_ball ((min_le_right _ _).trans (by norm_num))
  apply profile_local_lp_of_ball hn (zero_lt_one.trans hp) hk hR
  have hm := (profile_iterated_majorant hn hp he m).mono_measure
    (Measure.restrict_mono_set _ (ball_subset_ball (x := (0 : Point n)) (min_le_right δ _)))
  refine hm.of_le_mul (c := C)
    ((profile_measurable hn hk).mono_measure (Measure.restrict_mono_set _ hs)) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_restrict_of_ae (volume.ae_ne (0 : Point n))] with x hx hx₀
  have h := hu x ⟨hs hx, hx₀⟩ ((mem_ball_zero_iff.mp hx).trans_le (min_le_left _ _))
  have hb := Real.log_pos ((one_lt_div (norm_pos_iff.mpr hx₀)).mpr
    (mem_ball_zero_iff.mp (hs hx)))
  have hlog := Real.log_pos (lt_add_of_pos_right 1 hb)
  dsimp only at h ⊢
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), ← mul_div_assoc, ← mul_assoc]
  exact h

end EndpointFN.Profile

end
