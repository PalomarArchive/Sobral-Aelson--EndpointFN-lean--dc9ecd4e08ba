module

public import EndpointFN.Foundation.PerronBasic
public import EndpointFN.Foundation.Pucci
import EndpointFN.Foundation.WeightedPucciMean
import EndpointFN.Foundation.PucciMean
import EndpointFN.Foundation.PucciSimilarity
import EndpointFN.Foundation.PucciSecondLower
import Mathlib.Tactic.Linarith

/-! # Interior Harnack inequality for maximal Pucci solutions

The center controls the weighted average by superharmonicity. Near the
center the weight stays uniformly positive, so the maximal Pucci submean
bound controls all nearby values. No global bound on the solution is needed.
-/

public section

open MeasureTheory Metric Set Filter

namespace EndpointFN.Foundation

variable {n : ℕ} {l L : ℝ}

private theorem weighted_positive_integral {h : Point n → ℝ} {y : Point n}
    (hc : ContinuousOn h (ball 0 1)) (hp : ∀ z ∈ ball 0 1, 0 ≤ h z)
    (hy : y ∈ closedBall (0 : Point n) (1/8)) :
    (1/8) * (∫ z in ball y (1/8), max (h z) 0) ≤
      ∫ z in closedBall (0 : Point n) (1/2), radialWeight z * h z := by
  let K := closedBall (0 : Point n) (1/2)
  have h₁ : ball y (1/8) ⊆ ball (0 : Point n) (1/4) := by
    intro z hz
    rw [mem_ball]
    linarith only [dist_triangle z y 0, mem_ball.mp hz, mem_closedBall.mp hy]
  have h₂ : ball y (1/8) ⊆ K :=
    h₁.trans ((ball_subset_ball (by norm_num)).trans ball_subset_closedBall)
  have h₃ : K ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have hi : IntegrableOn (fun z => radialWeight z * h z) K :=
    (continuous_radialWeight.continuousOn.mul (hc.mono h₃)).integrableOn_compact
      (isCompact_closedBall _ _)
  have hn : 0 ≤ᵐ[volume.restrict K] (fun z => radialWeight z * h z) := by
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with z hz
    exact mul_nonneg (radialWeight_nonneg z) (hp z (h₃ hz))
  rw [← integral_const_mul]
  refine le_trans ?_ (integral_mono_measure (Measure.restrict_mono h₂ le_rfl) hn hi)
  apply integral_mono_of_nonneg (Eventually.of_forall fun z =>
    mul_nonneg (by norm_num) (le_max_right _ _)) (hi.mono_set h₂)
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  have hz' := hp z (h₃ (h₂ hz))
  rw [max_eq_left hz']
  exact mul_le_mul_of_nonneg_right (radialWeight_lower (h₁ hz)) hz'

private theorem exists_pucci_harnack_unit (hn : 2 ≤ n) (hl : 0 < l) (hlL : l ≤ L) :
    ∃ D : ℝ, 0 < D ∧ ∀ (h : Point n → ℝ),
      ordinary_subsolution (pucci L l) (ball 0 1) h →
      ordinary_subsolution (pucci l L) (ball 0 1) (-h) →
      (∀ z ∈ ball 0 1, 0 ≤ h z) → ∀ y ∈ closedBall (0 : Point n) (1/8), h y ≤ D * h 0 := by
  obtain ⟨C, hC, hmean⟩ := exists_pucci_subsolution_mean_bound hn hl hlL
  let A := ∫ z in closedBall (0 : Point n) (1/2), radialWeight z
  have ha : 0 < max 1 A := lt_max_of_lt_left one_pos
  refine ⟨(C * (8 * max 1 A)) / ((1/8:ℝ)^n), by positivity, ?_⟩
  intro h hs hd hp y hy
  have hw := pucci_min_radial_mean (by omega) hl hlL hd
  simp only [Pi.neg_apply, mul_neg, integral_neg, neg_le_neg_iff] at hw
  have hi := (weighted_positive_integral hs.2.1 hp hy).trans hw
  have hbound : (∫ z in ball y (1/8), max (h z) 0) ≤ 8 * max 1 A * h 0 := by
    have h₀ := mul_le_mul_of_nonneg_right (le_max_right 1 A) (hp 0 (mem_ball_self one_pos))
    unfold A at *
    linarith only [hi, h₀]
  have hsub : closedBall y (1/8) ⊆ ball (0 : Point n) 1 := by
    intro z hz
    rw [mem_ball]
    linarith only [mem_closedBall.mp hz, mem_closedBall.mp hy, dist_triangle z y 0]
  have hh := hmean y (1/8) h (by norm_num) (hs.2.1.mono hsub)
    (restrict_ordinary_subsolution hs isOpen_ball (ball_subset_closedBall.trans hsub))
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [hh, mul_le_mul_of_nonneg_left hbound hC.le]

/-- A nonnegative maximal Pucci solution is controlled by its center value
on the closed concentric ball of one eighth the original radius. -/
theorem exists_pucci_harnack (hn : 2 ≤ n) (hl : 0 < l) (hlL : l ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Point n) (r : ℝ) (h : Point n → ℝ),
      0 < r → homogeneous_solution (pucci L l) (ball x r) h →
      (∀ z ∈ ball x r, 0 ≤ h z) → ∀ y ∈ closedBall x (r/8), h y ≤ C * h x := by
  obtain ⟨C, hC, hunit⟩ := exists_pucci_harnack_unit hn hl hlL
  refine ⟨C, hC, ?_⟩
  intro x r h hr hu hp y hy
  let u := fun z => h (x + r • z)
  have hm : MapsTo (fun z => x + r • z) (ball 0 1) (ball x r) := by
    intro z hz
    change dist (x + r • z) x < r
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.mp hz)
  have hsub : ordinary_subsolution (pucci L l) (ball x r) h :=
    ⟨hu.1, hu.2.1, fun z hz v hv H hH => (hu.2.2 z hz v hv H hH).1⟩
  have hs : ordinary_subsolution (pucci L l) (ball 0 1) u := by
    simpa only [one_mul, add_zero] using
      ordinary_subsolution_pucci_similarity l L h _ _ x r 1 0 hsub isOpen_ball hr one_pos hm
  have hd : ordinary_subsolution (pucci l L) (ball 0 1) (-u) := by
    simpa only [one_mul, add_zero] using
      pucci_subsolution_similarity L l h _ _ x r 1 0
        (ordinary_min_neg_of_pucci_max_solution hu) isOpen_ball hr one_pos hm
  have hz : r⁻¹ • (y-x) ∈ closedBall (0 : Point n) (1/8) := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
      inv_mul_le_iff₀ hr, ← dist_eq_norm]
    linarith only [mem_closedBall.mp hy]
  simpa only [u, smul_inv_smul₀ hr.ne', add_sub_cancel, smul_zero, add_zero] using
    hunit u hs hd (fun _ hz => hp _ (hm hz)) _ hz

end EndpointFN.Foundation

end
