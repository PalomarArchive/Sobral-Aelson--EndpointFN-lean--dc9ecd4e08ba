module

public import EndpointFN.Foundation.PucciSecondBall
import EndpointFN.Foundation.PucciMean
import EndpointFN.Foundation.PucciSimilarity
import EndpointFN.Foundation.RhsComparison
import EndpointFN.Foundation.OrdinaryDifference
import EndpointFN.Foundation.PucciFamily
import EndpointFN.Foundation.SmoothABPDual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Pointwise lower bound on second differences of maximal Pucci solutions

The negative second difference is a maximal Pucci subsolution by addition
for the minimal operator and the dual sum inequality. Its mean bound then
converts the L¹ estimate into a bound at the center.
-/

public section

open Metric MeasureTheory Set Filter

namespace EndpointFN.Foundation

variable {n : ℕ} {l L r M : ℝ} {x y : Point n} {h : Point n → ℝ}

theorem ordinary_min_neg_of_pucci_max_solution
    (hu : homogeneous_solution (pucci L l) (ball x r) h) :
    ordinary_subsolution (pucci l L) (ball x r) (-h) := by
  simpa only [pucci_neg, neg_neg] using ordinary_subsolution_neg_of_homogeneous hu

/-- Both shifted values and the center value lie in the original domain, including
when the argument of the second difference is on the smaller sphere. -/
private theorem pucci_negative_second_difference (hn : 0 < n) (hl : 0 < l) (hlL : l ≤ L)
    (hr : 0 < r) (hu : homogeneous_solution (pucci L l) (ball x r) h)
    (hy : ‖y‖ < r/8) :
    let f := fun z => 2*h z - (h (z+y) + h (z-y))
    ContinuousOn f (closedBall x (r/2)) ∧ ordinary_subsolution (pucci L l) (ball x (r/2)) f := by
  intro f
  have hmap (v : Point n) (hv : ‖v‖ < r/8) :
      MapsTo (fun z => z+v) (closedBall x (r/2)) (ball x r) := by
    intro z hz
    have he : dist (z+v) z = ‖v‖ := by rw [dist_eq_norm, add_sub_cancel_left]
    exact mem_ball.mpr (by
      change dist (z+v) x < r
      linarith only [dist_triangle (z+v) z x, mem_closedBall.mp hz, he, hv, hr])
  have hsmall : closedBall x (r/2) ⊆ ball x r := closedBall_subset_ball (half_lt_self hr)
  have hny : ‖-y‖ < r/8 := by rwa [norm_neg]
  have hsub (v : Point n) (hv : ‖v‖ < r/8) :
      ordinary_subsolution (pucci l L) (ball x (r/2)) (fun z => -h (z+v)) := by
    have hm : MapsTo (fun z => v + (1 : ℝ) • z) (ball x (r/2)) (ball x r) := by
      intro z hz
      simpa only [one_smul, add_comm v] using hmap v hv (ball_subset_closedBall hz)
    simpa only [one_smul, one_mul, add_zero, Pi.neg_apply, add_comm v] using
      ordinary_subsolution_pucci_similarity L l (-h) _ _ v 1 1 0
        (ordinary_min_neg_of_pucci_max_solution hu) isOpen_ball one_pos one_pos hm
  have horig : ordinary_subsolution (pucci L l) (ball x r) h :=
    ⟨hu.1, hu.2.1, fun z hz v hv H hH => (hu.2.2 z hz v hv H hH).1⟩
  have hdouble : ordinary_subsolution (pucci L l) (ball x (r/2)) (fun z => 2*h z) := by
    have hm : MapsTo (fun z => (0 : Point n) + (1 : ℝ) • z) (ball x (r/2)) (ball x r) := by
      intro z hz
      simpa using hsmall (ball_subset_closedBall hz)
    simpa only [one_smul, zero_add, add_zero] using
      ordinary_subsolution_pucci_similarity l L h _ _ 0 1 2 0 horig isOpen_ball one_pos
        (by norm_num) hm
  have hsum := ordinary_subsolution_min_add hn hl hlL (hsub y hy) (hsub (-y) hny)
  have hdual : (fun X : Sym n => -pucci L l (-X)) = pucci l L := by
    funext X
    rw [pucci_neg, neg_neg]
  rw [← hdual] at hsum
  have htotal := pucci_subsolution_of_dual_sum hn hl hlL
    (in_family_pucci_max hl hlL).1 hdouble hsum
  have he : f = (fun z => 2*h z) + ((fun z => -h (z+y)) + fun z => -h (z + -y)) := by
    funext z
    simp only [f, Pi.add_apply, sub_eq_add_neg, neg_add]
  refine ⟨?_, he.symm ▸ htotal⟩
  have hc (v : Point n) (hv : ‖v‖ < r/8) :
      ContinuousOn (fun z => h (z+v)) (closedBall x (r/2)) :=
    hu.2.1.comp (continuous_id.add continuous_const).continuousOn (hmap v hv)
  simpa only [f, sub_eq_add_neg] using!
    (continuousOn_const (c := (2 : ℝ)) |>.mul (hu.2.1.mono hsmall)).sub ((hc y hy).add (hc (-y) hny))

theorem exists_pucci_second_diff_lower (hn : 2 ≤ n) (hl : 0 < l) (hlL : l < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Point n) (r : ℝ) (h : Point n → ℝ) (M : ℝ),
      0 < r → 0 ≤ M → homogeneous_solution (pucci L l) (ball x r) h →
      (∀ z ∈ ball x r, |h z| ≤ M) → ∀ y : Point n, ‖y‖ < r/8 →
        2*h x - (h (x+y) + h (x-y)) ≤ C * M * ‖y‖ ^ 2 / r ^ 2 := by
  obtain ⟨C, hC, hmean⟩ := exists_pucci_subsolution_mean_bound hn hl hlL.le
  obtain ⟨D, hD, hmass⟩ := exists_pucci_second_diff_L1_ball hn hl hlL
  refine ⟨2 ^ n * C * D, by positivity, ?_⟩
  intro x r h M hr hM hu hb y hy
  let f := fun z => 2*h z - (h (z+y) + h (z-y))
  obtain ⟨hc, hs⟩ := pucci_negative_second_difference (by omega) hl hlL.le hr hu hy
  have hnorm := hmass x r h M hr hM (ordinary_min_neg_of_pucci_max_solution hu) hb y hy
  have h₁ := hmean x (r/2) f (half_pos hr) hc hs
  have hi : IntegrableOn (fun z => |f z|) (ball x (r/2)) :=
    (hc.abs.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have h₂ : (∫ z in ball x (r/2), max (f z) 0) ≤ D * r ^ (n-2) * ‖y‖ ^ 2 * M := by
    have h₃ : (∫ z in ball x (r/2), |f z|) ≤ D * r ^ (n-2) * ‖y‖ ^ 2 * M := by
      simpa only [f, abs_sub_comm (2*h _)] using hnorm
    exact (integral_mono_of_nonneg (Eventually.of_forall fun _ => le_max_right _ _) hi
      (Eventually.of_forall fun z => max_le (le_abs_self _) (abs_nonneg _))).trans h₃
  have h := h₁.trans (mul_le_mul_of_nonneg_left h₂ hC.le)
  change f x ≤ _
  apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
  apply le_of_mul_le_mul_left _ (pow_pos hr (n-2))
  have hp : r ^ (n-2) * r^2 = r^n := by rw [← pow_add, Nat.sub_add_cancel hn]
  calc
    _ = (2 : ℝ) ^ n * ((r/2)^n * f x) := by
      rw [← mul_assoc ((2 : ℝ)^n), ← mul_pow, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
        ← hp]
      ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2^n)).trans_eq ?_
      ring

end EndpointFN.Foundation

end
