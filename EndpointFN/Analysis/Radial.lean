module

public import EndpointFN.Frozen.Point
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Asymptotics

/-!
# Radial power and logarithm criterion

The integrability test following Proposition 7.1 concerns the scalar majorant.
We use polar coordinates, then put `t = 1 - log r` in the weighted radial integral.
-/

public section

open MeasureTheory Set Metric Filter

namespace EndpointFN.Analysis

/-- On a punctured ball only the radial profile matters. The Jacobian contributes
`n - 1` to the power of the radius. -/
private theorem memLp_radial_iff_integrableOn {n : ℕ} {α m p R : ℝ}
    (hn : 2 ≤ n) (hp : 0 < p) (hR : R < 1) {g : Point n → ℝ}
    (hg : ∀ x ∈ ball (0 : Point n) 1 \ {0},
      g x = ‖x‖ ^ (α - 1) * (1 + Real.log (1 / ‖x‖)) ^ (m - 1)) :
    MemLp g (ENNReal.ofReal p) (volume.restrict (ball (0 : Point n) R)) ↔
      IntegrableOn (fun r : ℝ =>
        r ^ (-(p * (1 - α) - (n : ℝ)) - 1) * (1 - Real.log r) ^ (p * (m - 1))) (Ioo 0 R) := by
  have : NeZero n := ⟨by omega⟩
  let f : ℝ → ℝ := fun r => r ^ (α - 1) * (1 - Real.log r) ^ (m - 1)
  have hf : Measurable fun x : Point n => f ‖x‖ := by
    unfold f
    fun_prop
  have hzero : ∀ᵐ x : Point n, x ≠ 0 := volume.ae_ne 0
  have heq : g =ᵐ[volume.restrict (ball (0 : Point n) R)] fun x => f ‖x‖ := by
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hzero] with x hx hx₀
    rw [hg x ⟨ball_subset_ball hR.le hx, hx₀⟩, one_div, Real.log_inv, ← sub_eq_add_neg]
  rw [memLp_congr_ae heq, ← integrable_norm_rpow_iff hf.aestronglyMeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]
  refine (integrableOn_fun_norm_addHaar (volume : Measure (Point n))
    (r := R) (f := fun r => ‖f r‖ ^ p)).trans ?_
  refine integrableOn_congr_fun ?_ measurableSet_Ioo
  intro r hr
  have hlog : 0 < 1 - Real.log r :=
    sub_pos.mpr ((Real.log_nonpos hr.1.le (hr.2.trans hR).le).trans_lt zero_lt_one)
  have hpos : 0 ≤ f r :=
    mul_nonneg (Real.rpow_nonneg hr.1.le _) (Real.rpow_nonneg hlog.le _)
  have hdim : Module.finrank ℝ (Point n) = n := finrank_euclideanSpace_fin
  dsimp only
  rw [hdim, smul_eq_mul, Real.norm_of_nonneg hpos]
  unfold f
  rw [Real.mul_rpow (Real.rpow_nonneg hr.1.le _) (Real.rpow_nonneg hlog.le _),
    ← Real.rpow_mul hr.1.le, ← Real.rpow_mul hlog.le, ← mul_assoc, ← Real.rpow_natCast,
    ← Real.rpow_add hr.1, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
    mul_comm (m - 1) p]
  congr 2
  ring

/-- The change of variables `r = exp (1 - t)` maps the logarithmic tail onto
the open radial interval. The constant `exp (-a)` has no effect on integrability. -/
private theorem integrableOn_radial_iff_exp_mul_rpow {R : ℝ} (hR : 0 < R) (a b : ℝ) :
    IntegrableOn (fun r : ℝ => r ^ (-a - 1) * (1 - Real.log r) ^ b) (Ioo 0 R) ↔
      IntegrableOn (fun t : ℝ => Real.exp (a * t) * t ^ b) (Ioi (1 - Real.log R)) := by
  let f : ℝ → ℝ := fun t => Real.exp (1 - t)
  let s := Ioi (1 - Real.log R)
  have himage : Set.image f s = Ioo 0 R := by
    ext r
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨Real.exp_pos _, (Real.lt_log_iff_exp_lt hR).mp ?_⟩
      exact sub_lt_comm.mp ht
    · rintro ⟨hr, hrR⟩
      refine ⟨1 - Real.log r, sub_lt_sub_left (Real.log_lt_log hr hrR) 1, ?_⟩
      unfold f
      rw [sub_sub_cancel, Real.exp_log hr]
  have hinj : InjOn f s :=
    fun _ _ _ _ h => sub_right_injective (Real.exp_injective h)
  have hderiv : ∀ t ∈ s, HasDerivWithinAt f (-Real.exp (1 - t)) s t := by
    intro t _
    simpa only [id_eq, mul_neg_one] using
      (((hasDerivAt_id t).const_sub 1).exp.hasDerivWithinAt (s := s))
  rw [← himage, integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi hderiv hinj]
  refine Iff.trans ?_ (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (Real.exp_ne_zero (-a)))
    (fun t : ℝ => Real.exp (a * t) * t ^ b))
  refine integrableOn_congr_fun ?_ measurableSet_Ioi
  intro t _
  dsimp only [f]
  rw [smul_eq_mul, abs_neg, abs_of_pos (Real.exp_pos _), Real.log_exp, sub_sub_cancel,
    ← Real.exp_mul, ← mul_assoc, ← Real.exp_add, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- An exponential dominates every power at infinity. With no exponential
factor the exact endpoint is the ordinary power integral test. -/
private theorem integrableOn_exp_mul_rpow_iff {T : ℝ} (hT : 0 < T) (a b : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp (a * t) * t ^ b) (Ioi T) ↔
      a < 0 ∨ (a = 0 ∧ b < -1) := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · refine iff_of_true ?_ (Or.inl ha)
    have hc : ContinuousOn (fun t : ℝ => Real.exp (a * t) * t ^ b) (Ici T) :=
      (continuous_const.mul continuous_id).rexp.continuousOn.mul
        (continuousOn_id.rpow_const fun _ ht => Or.inl (hT.trans_le ht).ne')
    obtain ⟨c, hac, hc₀⟩ := exists_between ha
    rw [← integrableOn_Ici_iff_integrableOn_Ioi]
    exact (hc.locallyIntegrableOn measurableSet_Ici).integrableOn_of_isBigO_atTop
      (isLittleO_exp_mul_rpow_of_lt b hac).isBigO
      ⟨Ioi T, Ioi_mem_atTop T, integrableOn_exp_mul_Ioi hc₀ T⟩
  · simpa only [zero_mul, Real.exp_zero, one_mul, lt_self_iff_false, true_and, false_or]
      using (integrableOn_Ioi_rpow_iff (s := b) hT)
  · refine iff_of_false ?_ (fun h => h.elim ha.not_gt fun h' => ha.ne' h'.1)
    intro hint
    obtain ⟨c, hc⟩ := (tendsto_exp_mul_div_rpow_atTop (-b) a ha).eventually
      (eventually_ge_atTop 1) |>.exists_forall_of_atTop
    have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioi (max T c)) := by
      refine (hint.mono_set (Ioi_subset_Ioi (le_max_left T c))).mono'
        measurable_const.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht₀ := hT.trans ((le_max_left T c).trans_lt ht)
      have ht' := hc t ((le_max_right T c).trans ht.le)
      rw [Real.rpow_neg ht₀.le, div_inv_eq_mul] at ht'
      simpa only [norm_one] using ht'
    exact not_integrableOn_Ioi_rpow_of_neg_one_le (a := max T c) (s := 0) (by norm_num)
      (by simpa only [Real.rpow_zero] using hconst)

/-- Integrability of the scalar majorant in §7, including the logarithmic boundary case.
For every finite positive exponent the radial majorant belongs to strong `Lᵖ` near
zero exactly below the power threshold or in the integrable logarithmic case. -/
theorem S4_radial_criterion :
    ∀ (n : ℕ) (α m p : ℝ), 2 ≤ n → 0 < α → α < 1 → 0 < p →
    ∀ g : Point n → ℝ,
      (∀ x ∈ ball (0 : Point n) 1 \ {0},
        g x = ‖x‖ ^ (α - 1) * (1 + Real.log (1 / ‖x‖)) ^ (m - 1)) →
      ((∃ R : ℝ, 0 < R ∧ R < 1 ∧
          MemLp g (ENNReal.ofReal p) (volume.restrict (ball (0 : Point n) R))) ↔
        p * (1 - α) < (n : ℝ) ∨
          (p * (1 - α) = (n : ℝ) ∧ p * (m - 1) < -1)) := by
  intro n α m p hn _hα _hα' hp g hg
  have hball (R : ℝ) (hR : 0 < R) (hR' : R < 1) :=
    (memLp_radial_iff_integrableOn hn hp hR' hg).trans <|
      (integrableOn_radial_iff_exp_mul_rpow hR _ _).trans <|
        integrableOn_exp_mul_rpow_iff
          (sub_pos.mpr ((Real.log_nonpos hR.le hR'.le).trans_lt zero_lt_one)) _ _
  simp only [sub_neg, sub_eq_zero] at hball
  constructor
  · rintro ⟨R, hR, hR', hint⟩
    exact (hball R hR hR').mp hint
  · intro h
    obtain ⟨R, hR, hR'⟩ := exists_between (zero_lt_one : (0 : ℝ) < 1)
    exact ⟨R, hR, hR', (hball R hR hR').mpr h⟩

end EndpointFN.Analysis
