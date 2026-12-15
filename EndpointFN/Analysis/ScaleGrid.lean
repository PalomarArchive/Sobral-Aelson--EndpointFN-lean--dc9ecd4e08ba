module

public import EndpointFN.Frozen.LogWeight
public import EndpointFN.Frozen.Recurrence
public import EndpointFN.Analysis.CriticalScales
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The physical radii in the two scale selections of §6

The weighted iteration uses the logarithmic coordinate. Its inverse gives
the explicit decreasing radii in Theorems 6.1 and 6.2. The two ratios below
retain the real exponents and the terminal scale from the printed formulas.
-/

public section
noncomputable section

open Set Filter
open scoped Topology NNReal

namespace EndpointFN.Analysis

variable {R Q : ℝ}

/-- The radius with logarithmic weight `t`, expressed as an element of `(0,R]`. -/
@[expose] def scaleRadius (hR : 0 < R) (t : ℝ) (ht : 1 ≤ t) : Ioc (0 : ℝ) R :=
  ⟨R * Real.exp (1 - t), mul_pos hR (Real.exp_pos _),
    mul_le_of_le_one_right hR.le (Real.exp_le_one_iff.mpr (sub_nonpos.mpr ht))⟩

theorem logWeight_scaleRadius (hR : 0 < R) {t : ℝ} (ht : 1 ≤ t) :
    logWeight (scaleRadius hR t ht) = t := by
  change 1 + Real.log (R / (R * Real.exp (1 - t))) = t
  have he := Real.exp_pos (1 - t)
  rw [Real.log_div hR.ne' (mul_pos hR he).ne', Real.log_mul hR.ne' he.ne', Real.log_exp]
  ring

/-- Uniqueness identifies any choice at weight `t` with the explicit physical radius. -/
theorem eq_scaleRadius_of_logWeight_eq (hR : 0 < R) {t : ℝ} (ht : 1 ≤ t)
    (r : Ioc (0 : ℝ) R) (hr : logWeight r = t) : r = scaleRadius hR t ht := by
  have he := hr.trans (logWeight_scaleRadius hR ht).symm
  unfold logWeight at he
  rw [add_right_inj, Real.log_div hR.ne' r.property.1.ne',
    Real.log_div hR.ne' (scaleRadius hR t ht).property.1.ne', sub_right_inj] at he
  exact Subtype.ext ((Real.log_injOn_pos r.property.1 (scaleRadius hR t ht).property.1) he)

private theorem strictAnti_scaleRadius (hR : 0 < R) {u : ℕ → ℝ}
    (hu : StrictMono u) (h : ∀ k, 1 ≤ u k) :
    StrictAnti (fun k ↦ (scaleRadius hR (u k) (h k)).val) :=
  fun _ _ hij ↦ mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.mpr (sub_lt_sub_left (hu hij) 1)) hR

private theorem tendsto_scaleRadius (hR : 0 < R) {u : ℕ → ℝ}
    (hu : Tendsto u atTop atTop) (h : ∀ k, 1 ≤ u k) :
    Tendsto (fun k ↦ (scaleRadius hR (u k) (h k)).val) atTop (𝓝 0) := by
  have ht : Tendsto (fun k ↦ u k - 1) atTop atTop := by
    simp only [sub_eq_add_neg]
    exact hu.atTop_add tendsto_const_nhds
  simpa only [scaleRadius, Function.comp_def, neg_sub, mul_zero] using
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul R

/-- The forcing ratio before division by the weight at the next scale. -/
theorem scaleRadius_ratio (hR : 0 < R) {t s : ℝ} (ht : 1 ≤ t) (hs : 1 ≤ s) (η β : ℝ) :
    (scaleRadius hR t ht).val ^ η / (scaleRadius hR s hs).val ^ β =
      R ^ (η - β) * Real.exp (η * (1 - t) - β * (1 - s)) := by
  dsimp only [scaleRadius]
  rw [Real.mul_rpow hR.le (Real.exp_pos _).le, Real.mul_rpow hR.le (Real.exp_pos _).le,
    ← Real.exp_mul, ← Real.exp_mul, Real.rpow_sub hR, Real.exp_sub, mul_comm η, mul_comm β]
  exact mul_div_mul_comm _ _ _ _

/-- Theorem 6.1. -/
abbrev logRadius (hR : 0 < R) (hQ : 1 < Q) (k : ℕ) : Ioc (0 : ℝ) R :=
  scaleRadius hR (Q ^ k) (one_le_pow₀ hQ.le)

theorem logRadius_val (hR : 0 < R) (hQ : 1 < Q) (k : ℕ) :
    (logRadius hR hQ k).val = R * Real.exp (1 - Q ^ k) := rfl

theorem logRadius_zero (hR : 0 < R) (hQ : 1 < Q) : (logRadius hR hQ 0).val = R := by
  rw [logRadius_val, pow_zero, sub_self, Real.exp_zero, mul_one]

theorem strictAnti_logRadius (hR : 0 < R) (hQ : 1 < Q) :
    StrictAnti (fun k ↦ (logRadius hR hQ k).val) :=
  strictAnti_scaleRadius hR (pow_right_strictMono₀ hQ) (fun _ ↦ one_le_pow₀ hQ.le)

theorem tendsto_logRadius (hR : 0 < R) (hQ : 1 < Q) :
    Tendsto (fun k ↦ (logRadius hR hQ k).val) atTop (𝓝 0) :=
  tendsto_scaleRadius hR (tendsto_pow_atTop_atTop_of_one_lt hQ) (fun _ ↦ one_le_pow₀ hQ.le)

theorem logWeight_logRadius (hR : 0 < R) (hQ : 1 < Q) (k : ℕ) :
    logWeight (logRadius hR hQ k) = Q ^ k :=
  logWeight_scaleRadius hR (one_le_pow₀ hQ.le)

theorem logWeight_logRadius_succ (hR : 0 < R) (hQ : 1 < Q) (k : ℕ) :
    logWeight (logRadius hR hQ (k + 1)) = Q * logWeight (logRadius hR hQ k) := by
  rw [logWeight_logRadius, logWeight_logRadius, pow_succ']

theorem one_le_criticalScale (k : ℕ) : 1 ≤ criticalScale k :=
  criticalScale_zero ▸ strictMono_criticalScale.monotone (Nat.zero_le k)

/-- Theorem 6.2. -/
abbrev squareRadius (hR : 0 < R) (k : ℕ) : Ioc (0 : ℝ) R :=
  scaleRadius hR (criticalScale k) (one_le_criticalScale k)

theorem squareRadius_val (hR : 0 < R) (k : ℕ) :
    (squareRadius hR k).val = R * Real.exp (1 - ((k : ℝ) + 1) ^ 2) := rfl

theorem squareRadius_zero (hR : 0 < R) : (squareRadius hR 0).val = R := by
  rw [squareRadius_val, Nat.cast_zero, zero_add, one_pow, sub_self, Real.exp_zero, mul_one]

theorem strictAnti_squareRadius (hR : 0 < R) :
    StrictAnti (fun k ↦ (squareRadius hR k).val) :=
  strictAnti_scaleRadius hR strictMono_criticalScale one_le_criticalScale

theorem tendsto_squareRadius (hR : 0 < R) :
    Tendsto (fun k ↦ (squareRadius hR k).val) atTop (𝓝 0) :=
  tendsto_scaleRadius hR tendsto_criticalScale one_le_criticalScale

theorem logWeight_squareRadius (hR : 0 < R) (k : ℕ) :
    logWeight (squareRadius hR k) = ((k : ℝ) + 1) ^ 2 :=
  logWeight_scaleRadius hR (t := criticalScale k) (one_le_criticalScale k)

theorem logWeight_squareRadius_sub (hR : 0 < R) (k : ℕ) :
    logWeight (squareRadius hR (k + 1)) - logWeight (squareRadius hR k) =
      2 * (k : ℝ) + 3 := by
  rw [logWeight_squareRadius, logWeight_squareRadius, Nat.cast_add, Nat.cast_one]
  ring

/-- Before dividing by the power of the next logarithmic weight. -/
theorem logRadius_ratio (hR : 0 < R) (hQ : 1 < Q) (η β : ℝ) (k : ℕ) :
    (logRadius hR hQ k).val ^ η / (logRadius hR hQ (k + 1)).val ^ β =
      R ^ (η - β) * Real.exp (η - β - (η - β * Q) * Q ^ k) := by
  rw [logRadius, logRadius, scaleRadius_ratio, pow_succ]
  congr 2
  ring

/-- The full perturbative ratio in Theorem 6.1. -/
theorem logRadius_weighted_ratio (hR : 0 < R) (hQ : 1 < Q) (η β m : ℝ) (k : ℕ) :
    (logRadius hR hQ k).val ^ η /
      ((logRadius hR hQ (k + 1)).val ^ β * logWeight (logRadius hR hQ (k + 1)) ^ m) =
    R ^ (η - β) * (Real.exp (η - β - (η - β * Q) * Q ^ k) / (Q * Q ^ k) ^ m) := by
  rw [div_mul_eq_div_div, logRadius_ratio, logWeight_logRadius_succ, logWeight_logRadius,
    mul_div_assoc]

/-- Including the endpoint `Q = η / β`. -/
theorem logRadius_weighted_ratio_le {β η m : ℝ} (hR : 0 < R) (hQ : 1 < Q)
    (hβ : 0 < β) (hQη : Q ≤ η / β) (hm : 0 < m) (k : ℕ) :
    (logRadius hR hQ k).val ^ η /
      ((logRadius hR hQ (k + 1)).val ^ β * logWeight (logRadius hR hQ (k + 1)) ^ m) ≤
    Real.exp (η - β) * R ^ (η - β) := by
  have hgap : 0 ≤ η - β * Q := sub_nonneg.mpr
    (by rw [mul_comm]; exact (le_div_iff₀ hβ).mp hQη)
  have hpow := one_le_pow₀ hQ.le (n := k)
  have hw := Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hQ.le hpow) hm.le
  rw [logRadius_weighted_ratio, mul_comm (Real.exp (η - β))]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hR.le _)
  exact (div_le_self (Real.exp_pos _).le hw).trans (Real.exp_le_exp.mpr
    (sub_le_self _ (mul_nonneg hgap (zero_le_one.trans hpow))))

/-- Before the exponential weight is applied. -/
theorem squareRadius_ratio (hR : 0 < R) (β : ℝ) (k : ℕ) :
    (squareRadius hR k).val ^ β / (squareRadius hR (k + 1)).val ^ β =
    Real.exp (β * (2 * (k : ℝ) + 3)) := by
  rw [squareRadius, squareRadius, scaleRadius_ratio, sub_self, Real.rpow_zero, one_mul,
    criticalScale, criticalScale, Nat.cast_add, Nat.cast_one]
  congr 1
  ring

/-- The full critical perturbative term, including the forcing amplitude. -/
theorem squareRadius_weighted_ratio (hR : 0 < R) (β B A : ℝ) (k : ℕ) :
    A * ((squareRadius hR k).val ^ β /
      ((squareRadius hR (k + 1)).val ^ β * Real.exp (B * ((k : ℝ) + 2)))) =
    A * Real.exp (β * (2 * (k : ℝ) + 3) - B * ((k : ℝ) + 2)) := by
  rw [div_mul_eq_div_div, squareRadius_ratio, Real.exp_sub]

/-- The bound holds with coefficient one at all steps. -/
theorem squareRadius_weighted_ratio_le {β B A : ℝ} (hR : 0 < R)
    (hβ : 0 < β) (hB : 2 * β < B) (hA : 0 ≤ A) (k : ℕ) :
    A * ((squareRadius hR k).val ^ β /
      ((squareRadius hR (k + 1)).val ^ β * Real.exp (B * ((k : ℝ) + 2)))) ≤ A := by
  rw [squareRadius_weighted_ratio]
  apply mul_le_of_le_one_right hA
  apply Real.exp_le_one_iff.mpr
  have h := mul_le_mul_of_nonneg_right hB.le (show 0 ≤ (k : ℝ) + 2 by positivity)
  linarith only [h, hβ]

variable {C₀ β A η : ℝ} {E : Ioc (0 : ℝ) R → ℝ≥0}

/-- Apply the strict recurrence once and divide by the inner radius power and weight. -/
private theorem weighted_recurrence_step (hE : recurrence C₀ β A η E)
    {s r : Ioc (0 : ℝ) R} (hsr : s.val < r.val) {v w : ℝ} (hv : 0 < v) (hw : 0 < w) :
    (E s : ℝ) / (s.val ^ β * v) ≤
    C₀ * (w / v) * ((E r : ℝ) / (r.val ^ β * w)) +
      A * (r.val ^ η / (s.val ^ β * v)) := by
  have hs := Real.rpow_pos_of_pos s.property.1 β
  have hr := Real.rpow_pos_of_pos r.property.1 β
  apply (div_le_div_of_nonneg_right (hE s r hsr) (mul_pos hs hv).le).trans_eq
  rw [Real.div_rpow s.property.1.le r.property.1.le]
  field_simp

/-- The geometric logarithmic grid produces the coefficient `C₀ Q⁻ᵐ`. -/
theorem logRadius_recurrence_step (hR : 0 < R) (hQ : 1 < Q) (m : ℝ)
    (hE : recurrence C₀ β A η E) (k : ℕ) :
    let r := logRadius hR hQ
    let Y := fun i ↦ (E (r i) : ℝ) / ((r i).val ^ β * logWeight (r i) ^ m)
    Y (k + 1) ≤ C₀ * Q ^ (-m) * Y k +
      A * ((r k).val ^ η / ((r (k + 1)).val ^ β * logWeight (r (k + 1)) ^ m)) := by
  intro r Y
  have hq := zero_lt_one.trans hQ
  have hl (i : ℕ) : 0 < logWeight (r i) := by
    rw [show r i = logRadius hR hQ i from rfl, logWeight_logRadius]
    exact pow_pos hq _
  have hw (i : ℕ) := Real.rpow_pos_of_pos (hl i) m
  have hratio : logWeight (r k) ^ m / logWeight (r (k + 1)) ^ m = Q ^ (-m) := by
    rw [show logWeight (r (k + 1)) = Q * logWeight (r k) from
      logWeight_logRadius_succ hR hQ k, Real.mul_rpow hq.le (hl k).le, Real.rpow_neg hq.le]
    have hk := hw k
    field_simp
  rw [← hratio]
  exact weighted_recurrence_step hE (strictAnti_logRadius hR hQ (Nat.lt_succ_self k))
    (hw (k + 1)) (hw k)

/-- The square grid produces the coefficient `C₀ exp (-B)`. -/
theorem squareRadius_recurrence_step (hR : 0 < R) (B : ℝ)
    (hE : recurrence C₀ β A β E) (k : ℕ) :
    let r := squareRadius hR
    let Y := fun i ↦ (E (r i) : ℝ) / ((r i).val ^ β * Real.exp (B * ((i : ℝ) + 1)))
    Y (k + 1) ≤ C₀ * Real.exp (-B) * Y k +
      A * ((r k).val ^ β / ((r (k + 1)).val ^ β * Real.exp (B * ((k : ℝ) + 2)))) := by
  intro r Y
  have hratio : Real.exp (B * ((k : ℝ) + 1)) / Real.exp (B * ((k : ℝ) + 2)) =
      Real.exp (-B) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  dsimp only [Y]
  rw [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two, ← hratio]
  exact weighted_recurrence_step hE (strictAnti_squareRadius hR (Nat.lt_succ_self k))
    (Real.exp_pos _) (Real.exp_pos _)

end EndpointFN.Analysis
end
end
