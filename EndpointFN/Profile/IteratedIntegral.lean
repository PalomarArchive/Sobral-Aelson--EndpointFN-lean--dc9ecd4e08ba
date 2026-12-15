module

public import EndpointFN.Frozen.Point
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The iterated-logarithmic profile integral

For Proposition 7.1 use t = log(1 + log(1/r)). The transformed integrand
is an arbitrary power of t times exp((1-p)t), integrable for p > 1.
The interval starts at a positive t, which handles negative powers as well.
-/

public section

open MeasureTheory Set Metric Filter

namespace EndpointFN.Profile

/-- An exponential with negative rate integrates any real power away from zero. -/
private theorem integrableOn_exp_mul_power {T a : ℝ} (hT : 0 < T) (ha : a < 0) (b : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp (a * t) * t ^ b) (Ioi T) := by
  have hc : ContinuousOn (fun t : ℝ => Real.exp (a * t) * t ^ b) (Ici T) :=
    (continuous_const.mul continuous_id).rexp.continuousOn.mul
      (continuousOn_id.rpow_const fun _ ht => Or.inl (hT.trans_le ht).ne')
  obtain ⟨c, hac, hc₀⟩ := exists_between ha
  rw [← integrableOn_Ici_iff_integrableOn_Ioi]
  exact (hc.locallyIntegrableOn measurableSet_Ici).integrableOn_of_isBigO_atTop
    (isLittleO_exp_mul_rpow_of_lt b hac).isBigO
    ⟨Ioi T, Ioi_mem_atTop T, integrableOn_exp_mul_Ioi hc₀ T⟩

/-- The half-ball integral in Proposition 7.1 is finite at every real exponent. -/
theorem profile_iterated_integral {p : ℝ} (hp : 1 < p) (m : ℝ) :
    IntegrableOn (fun r : ℝ =>
      Real.log (1 + Real.log (1 / r)) ^ (p * (m - 1)) /
        (r * (1 + Real.log (1 / r)) ^ p)) (Ioo 0 (1 / 2)) := by
  let T := Real.log (1 - Real.log (1 / 2))
  let f := fun t : ℝ => Real.exp (1 - Real.exp t)
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hneg := Real.log_neg hhalf (by norm_num)
  have hT : 0 < T := Real.log_pos (by linarith only [hneg])
  have himage : Set.image f (Ioi T) = Ioo 0 (1 / 2) := by
    ext r
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨Real.exp_pos _, (Real.lt_log_iff_exp_lt hhalf).mp ?_⟩
      exact sub_lt_comm.mp ((Real.log_lt_iff_lt_exp (by linarith only [hneg])).mp ht)
    · rintro ⟨hr, hr'⟩
      have hle := sub_lt_sub_left (Real.log_lt_log hr hr') 1
      have hpos : 0 < 1 - Real.log (1 / 2) := by linarith only [hneg]
      refine ⟨Real.log (1 - Real.log r), Real.log_lt_log hpos hle, ?_⟩
      unfold f
      rw [Real.exp_log (hpos.trans hle), sub_sub_cancel, Real.exp_log hr]
  have hinj : InjOn f (Ioi T) :=
    fun _ _ _ _ h => Real.exp_injective (sub_right_injective (Real.exp_injective h))
  have hderiv : ∀ t ∈ Ioi T, HasDerivWithinAt f
      (-(Real.exp (1 - Real.exp t) * Real.exp t)) (Ioi T) t := by
    intro t _
    simpa only [mul_neg] using
      (((Real.hasDerivAt_exp t).const_sub 1).exp.hasDerivWithinAt (s := Ioi T))
  rw [← himage, integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi hderiv hinj]
  refine (integrableOn_congr_fun ?_ measurableSet_Ioi).mpr
    (integrableOn_exp_mul_power hT (sub_neg.mpr hp) (p * (m - 1)))
  intro t _
  dsimp only [f]
  rw [smul_eq_mul, abs_neg, abs_of_pos (by positivity), one_div, Real.log_inv,
    Real.log_exp, ← sub_eq_add_neg, sub_sub_cancel, Real.log_exp, ← Real.exp_mul,
    show (1 - p) * t = t - t * p by ring, Real.exp_sub]
  field_simp
  rw [mul_assoc, ← Real.exp_add, show p * t + t * (1 - p) = t by ring, mul_comm]

end EndpointFN.Profile

end
