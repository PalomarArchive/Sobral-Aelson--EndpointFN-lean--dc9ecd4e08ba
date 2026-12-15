module

public import EndpointFN.Foundation.PucciSecondDifference
import EndpointFN.Foundation.PucciSimilarity
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Scaling the Pucci second-difference integral to arbitrary balls -/

public section

open MeasureTheory Metric Set

namespace EndpointFN.Foundation

variable {n : ℕ} {l L r : ℝ}

/-- Change variables by translation and a positive dilation in a ball integral. -/
theorem integral_ball_add_smul (x : Point n) (hr : 0 < r) (s : ℝ) (f : Point n → ℝ) :
    (∫ z in ball x (r*s), f z) =
      r ^ n * ∫ z in ball (0 : Point n) s, f (x + r • z) := by
  let g := (ball x (r*s)).indicator f
  have he : (ball (0 : Point n) s).indicator (fun z => f (x + r • z)) =
      fun z => g (x + r • z) := by
    funext z
    have hmem : x + r • z ∈ ball x (r*s) ↔ z ∈ ball (0 : Point n) s := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr, mul_lt_mul_iff_right₀ hr, mem_ball_zero_iff]
    unfold g
    by_cases hz : z ∈ ball (0 : Point n) s
    · rw [indicator_of_mem hz, indicator_of_mem (hmem.mpr hz)]
    · rw [indicator_of_notMem hz, indicator_of_notMem (mt hmem.mp hz)]
  have ha := Measure.integral_comp_smul_of_nonneg volume (fun z => g (x+z)) r (hR := hr.le)
  rw [finrank_euclideanSpace_fin, smul_eq_mul, integral_add_left_eq_self] at ha
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
    he, ha, mul_inv_cancel_left₀ (pow_pos hr n).ne']

/-- The factor rⁿ is from volume, and the two powers in the denominator are
from the normalized translation vector. -/
theorem exists_pucci_second_diff_L1_ball (hn : 2 ≤ n) (hl : 0 < l) (hlL : l < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Point n) (r : ℝ) (h : Point n → ℝ) (M : ℝ),
      0 < r → 0 ≤ M → ordinary_subsolution (pucci l L) (ball x r) (-h) →
      (∀ z ∈ ball x r, |h z| ≤ M) →
      ∀ y : Point n, ‖y‖ < r/8 →
        (∫ z in ball x (r/2), |h (z+y) + h (z-y) - 2*h z|) ≤
          C * r ^ (n-2) * ‖y‖ ^ 2 * M := by
  obtain ⟨C, hC, hunit⟩ := exists_pucci_second_diff_L1 hn hl hlL
  refine ⟨C, hC, ?_⟩
  intro x r h M hr hM hsub hb y hy
  let u := fun z => h (x + r • z)
  have hm : MapsTo (fun z => x + r • z) (ball 0 1) (ball x r) := by
    intro z hz
    change dist (x + r • z) x < r
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.mp hz)
  have hu : ordinary_subsolution (pucci l L) (ball 0 1) (-u) := by
    simpa only [one_mul, add_zero] using
      pucci_subsolution_similarity L l h _ _ x r 1 0 hsub isOpen_ball hr one_pos hm
  have hnorm : ‖r⁻¹ • y‖ = r⁻¹ * ‖y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  have hy' : ‖r⁻¹ • y‖ < 1/8 := by
    rw [hnorm, inv_mul_lt_iff₀ hr]
    linarith only [hy]
  have hest := hunit u M hM hu (fun _ hz => hb _ (hm hz)) _ hy'
  dsimp only [u] at hest
  simp only [smul_add, smul_sub, smul_inv_smul₀ hr.ne', ← add_assoc, ← add_sub_assoc, hnorm] at hest
  rw [show r/2 = r * (1/2) by ring, integral_ball_add_smul x hr]
  refine (mul_le_mul_of_nonneg_left hest (pow_pos hr n).le).trans_eq ?_
  have hp : r ^ n * (r⁻¹)^2 = r ^ (n-2) := by
    rw [inv_pow, ← pow_sub₀ _ hr.ne' hn]
  calc
    _ = C * (r ^ n * (r⁻¹)^2) * ‖y‖ ^ 2 * M := by ring
    _ = _ := by rw [hp]

end EndpointFN.Foundation

end
