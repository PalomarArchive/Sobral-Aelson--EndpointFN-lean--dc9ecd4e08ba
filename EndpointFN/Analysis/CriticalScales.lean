module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Critical Campanato scales

In Theorem 6.2 the logarithmic radii are consecutive squares. Their square roots
increase by one, so the exponential weight grows by a constant factor at each step.
-/

public section

open Filter

namespace EndpointFN.Analysis

/-- The critical exponential weight can always be chosen to make the iteration contractive. -/
theorem exists_critical_parameter {C₀ β : ℝ} (hC : 1 ≤ C₀) (hβ : 0 < β) :
    ∃ B : ℝ, 2 * β < B ∧ C₀ * Real.exp (-B) < 1 := by
  refine ⟨2 * β + C₀, lt_add_of_pos_right _ (zero_lt_one.trans_le hC), ?_⟩
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
  calc
    C₀ < 2 * β + C₀ := lt_add_of_pos_left _ (mul_pos zero_lt_two hβ)
    _ < 2 * β + C₀ + 1 := lt_add_of_pos_right _ zero_lt_one
    _ ≤ _ := Real.add_one_le_exp _

/-- The value of the logarithmic weight at the k-th radius in Theorem 6.2. -/
@[expose] noncomputable def criticalScale (k : ℕ) : ℝ := ((k : ℝ) + 1) ^ 2

@[simp] theorem criticalScale_zero : criticalScale 0 = 1 := by
  rw [criticalScale, Nat.cast_zero, zero_add, one_pow]

theorem strictMono_criticalScale : StrictMono criticalScale := by
  intro i j hij
  unfold criticalScale
  exact (sq_lt_sq₀ (by positivity) (by positivity)).2 (add_lt_add_left (Nat.cast_lt.2 hij) 1)

theorem tendsto_criticalScale : Tendsto criticalScale atTop atTop := by
  have h : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp h

@[simp] theorem sqrt_criticalScale (k : ℕ) : Real.sqrt (criticalScale k) = (k : ℝ) + 1 :=
  Real.sqrt_sq (by positivity)

theorem monotone_critical_weight {B : ℝ} (hB : 0 ≤ B) :
    Monotone (fun t : ℝ => Real.exp (B * Real.sqrt t)) :=
  fun _ _ h => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) hB)

/-- The normalized homogeneous term has coefficient exactly `C₀ * exp (-B)`. -/
theorem critical_weight_step (C₀ B : ℝ) (k : ℕ) :
    C₀ * Real.exp (B * Real.sqrt (criticalScale k)) =
      C₀ * Real.exp (-B) * Real.exp (B * Real.sqrt (criticalScale (k + 1))) := by
  rw [sqrt_criticalScale, sqrt_criticalScale, Nat.cast_add, Nat.cast_one, mul_assoc,
    ← Real.exp_add]
  congr 2
  ring

/-- Even at the next scale, the forcing is controlled by the current weight times `exp β`. -/
theorem critical_forcing_le {β B : ℝ} (h : 2 * β ≤ B) (k : ℕ) :
    Real.exp (β * (1 - criticalScale k) - β * (1 - criticalScale (k + 1))) ≤
      Real.exp β * Real.exp (B * Real.sqrt (criticalScale k)) := by
  rw [sqrt_criticalScale, ← Real.exp_add, Real.exp_le_exp]
  calc
    _ = β + 2 * β * ((k : ℝ) + 1) := by
      rw [criticalScale, criticalScale, Nat.cast_add, Nat.cast_one]
      ring
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right h (by positivity)) β

end EndpointFN.Analysis

end
