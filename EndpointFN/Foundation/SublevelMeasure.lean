module

public import EndpointFN.Foundation.PerronBasic
public import Mathlib.MeasureTheory.Measure.Real
import EndpointFN.Foundation.ContactSubset
import EndpointFN.Foundation.GaussianBarrier
import EndpointFN.Foundation.PerronTest
import EndpointFN.Foundation.PucciFamily
import EndpointFN.Foundation.SemiconvexABP
import EndpointFN.Foundation.SemiconvexJet
import EndpointFN.Foundation.SmoothExpansion
import EndpointFN.Foundation.SupConvolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-!
# Sublevel volume for a nonnegative Pucci supersolution

A semiconvex upper approximation of the negative supersolution is compared
with a shifted negative Gaussian. Positive upper contacts lie in a fixed
sublevel set. The Gaussian forces their slope determinant to vanish outside
the unit ball, so the contact volume estimate applies to the intersection.
-/

public section

open Set Metric MeasureTheory PLaplacian
open scoped RealInnerProductSpace ContDiff

namespace EndpointFN.Foundation

variable {n : ℕ} {l L R M C : ℝ} {F : Sym n → ℝ}
  {w : Point n → ℝ} {H : Point n → Sym n}

/-- The lower volume bound for one smooth comparison function is uniform in
the semiconvexity constant of the approximations. -/
private theorem exists_sublevel_bound_of_test (hn : 0 < n) (hl : 0 < l)
    (hF : elliptic l L F) (hR : 0 < R) (hC : 0 < C)
    (hw : ContDiff ℝ 2 w) (hH : ∀ y, has_hessian w y (H y))
    (hlow : ∀ y, 1 / 4 - M ≤ w y)
    (hin : ∀ y ∈ closedBall (0 : Point n) (R / 2), w y ≤ -2)
    (hsph : ∀ y ∈ sphere (0 : Point n) R, 1 / 4 ≤ w y)
    (hoff : ∀ y, 1 ≤ ‖y‖ → F (H y) ≤ 0) (hbound : ∀ y, max (F (H y)) 0 ≤ C) :
    ∃ d : ℝ, 0 < d ∧ ∀ u : Point n → ℝ,
      ContinuousOn u (closedBall 0 (2 * R)) →
      ordinary_subsolution F (ball 0 (2 * R)) (-u) →
      (∀ x ∈ closedBall (0 : Point n) (2 * R), 0 ≤ u x) →
      ∀ x₀ ∈ closedBall (0 : Point n) (R / 2), u x₀ ≤ 1 →
        d ≤ volume.real (ball (0 : Point n) 1 ∩ {x | u x ≤ M}) := by
  obtain ⟨d, hd, hcontact⟩ := exists_contact_subset_volume_bound n hR
    (show 0 ≤ (l⁻¹ * C) ^ n by positivity)
  refine ⟨d, hd, ?_⟩
  intro u hu hsub hnonneg x₀ hx₀ hu₀
  have hB : closedBall (0 : Point n) R ⊆ ball 0 (2 * R) :=
    closedBall_subset_ball (by linarith only [hR])
  have hK := hB.trans ball_subset_closedBall
  obtain ⟨q, c, hc, hq, hclose, happrox⟩ :=
    exists_semiconvex_subsolution hsub hR hB (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨A, hA, hs⟩ := smooth_upper_support hw (isCompact_closedBall (0 : Point n) R)
    (convex_closedBall 0 R)
  let W := fun y => q y - c * ‖y‖ ^ 2 - w y
  let P := fun y => subgradSel q y - (2 * c) • y - gradient w y
  have hcW : Continuous W :=
    ((convex_continuous hq).sub (continuous_const.mul (continuous_norm.pow 2))).sub hw.continuous
  have hlW : ∀ y ∈ closedBall (0 : Point n) R, ∀ z ∈ closedBall (0 : Point n) R,
      W y + ⟪P y, z - y⟫ - (c + A) * ‖z - y‖ ^ 2 ≤ W z := by
    intro y hy z hz
    unfold W P
    rw [inner_sub_left]
    linarith only [hs y hy z hz, semiconvex_lower_support hq c y z]
  have hWle (y : Point n) (hy : y ∈ closedBall 0 R) :
      W y ≤ -u y + 1 / 4 - w y := sub_le_sub (hclose y hy).2 le_rfl
  have hb : ∀ y ∈ sphere (0 : Point n) R, W y ≤ 0 := by
    intro y hy
    have hy' := sphere_subset_closedBall hy
    linarith only [hWle y hy', hsph y hy, hnonneg y (hK hy')]
  have hm : 1 ≤ W x₀ := by
    have hx := closedBall_subset_closedBall (half_le_self hR.le) hx₀
    have hlo : -u x₀ ≤ q x₀ - c * ‖x₀‖ ^ 2 := (hclose x₀ hx).1
    unfold W
    linarith only [hlo, hin x₀ hx₀, hu₀]
  let T := (ball (0 : Point n) R ∩ ball 0 1) ∩ (closedBall 0 (2 * R) ∩ u ⁻¹' Iic M)
  have hT : MeasurableSet T := (measurableSet_ball.inter measurableSet_ball).inter
    (hu.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic).measurableSet
  have hTsub : T ⊆ ball (0 : Point n) R := fun _ hy => hy.1.1
  have htarget : T ⊆ ball (0 : Point n) 1 ∩ {x | u x ≤ M} := fun _ hy => ⟨hy.1.2, hy.2.2⟩
  refine le_trans ?_ (measureReal_mono htarget
    ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne)
  apply hcontact 0 x₀ W P (c + A) T (add_nonneg hc.le hA) hcW.continuousOn hlW hb hx₀ hm hT hTsub
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_det_of_upper_contact hl hF hq happrox hw hH] with y hy hdet
  rintro ⟨hpos, hupper⟩
  obtain ⟨hdiff, hle⟩ := hdet hupper
  refine ⟨hdiff, hle.trans (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (hbound y) (by positivity)) n), ?_⟩
  intro hyT
  have hnorm : 1 ≤ ‖y‖ := by
    by_contra! hlt
    have hyK := ball_subset_closedBall hy
    have hy1 : y ∈ ball (0 : Point n) 1 := by simpa only [mem_ball, dist_zero_right] using hlt
    apply hyT
    refine ⟨⟨hy, hy1⟩, hK hyK, show u y ≤ M from ?_⟩
    linarith only [hpos, hWle y hyK, hlow y]
  rw [max_eq_right (hoff y hnorm), mul_zero, zero_pow hn.ne'] at hle
  exact abs_nonpos_iff.mp hle

/-- A point in the inner half ball with value at most one forces a uniform
positive volume of a fixed sublevel set inside the unit ball. -/
theorem exists_sublevel_measure_bound (hn : 2 ≤ n) (hl : 0 < l) (hlL : l ≤ L) :
    ∀ R : ℝ, 0 < R → ∃ d M : ℝ, 0 < d ∧ 0 < M ∧ ∀ u : Point n → ℝ,
      ContinuousOn u (closedBall 0 (2 * R)) →
      ordinary_subsolution (pucci L l) (ball 0 (2 * R)) (-u) →
      (∀ x ∈ closedBall (0 : Point n) (2 * R), 0 ≤ u x) →
      ∀ x₀ ∈ closedBall (0 : Point n) (R / 2), u x₀ ≤ 1 →
        d ≤ volume.real (ball (0 : Point n) 1 ∩ {x | u x ≤ M}) := by
  intro R hR
  obtain ⟨φ, H, M, C, hφ, _, hH, hM, hC, hupper, hin, hsph, hsign, hbound⟩ :=
    exists_gaussian_barrier n hl hlL hR one_pos
  let w := fun y => (-2 : ℝ) * φ y + 1 / 4
  let J := fun y => (-2 : ℝ) • H y
  have hw : ContDiff ℝ 2 w :=
    (contDiff_const.mul (hφ.of_le (by simp))).add contDiff_const
  have hJ (y) : has_hessian w y (J y) :=
    has_hessian_add_const (has_hessian_const_mul (hH y) (-2)) (1 / 4)
  have he (y) : pucci L l (J y) = -(2 * pucci l L (H y)) := by
    unfold J
    rw [neg_smul, pucci_neg, pucci_smul _ _ _ (by norm_num)]
  have hlow (y) : 1 / 4 - 2 * M ≤ w y := by
    unfold w
    linarith only [hupper y]
  have hi (y) (hy : y ∈ closedBall (0 : Point n) (R / 2)) : w y ≤ -2 := by
    unfold w
    linarith only [hin y hy]
  have hb (y) (hy : y ∈ sphere (0 : Point n) R) : 1 / 4 ≤ w y := by
    simp only [w, hsph y hy, mul_zero, zero_add, le_refl]
  have hoff (y) (hy : 1 ≤ ‖y‖) : pucci L l (J y) ≤ 0 := by
    rw [he]
    linarith only [hsign y hy]
  have hc (y) : max (pucci L l (J y)) 0 ≤ 2 * C := by
    rw [he]
    exact max_le (by linarith only [(le_max_left _ _).trans (hbound y)]) (by positivity)
  obtain ⟨d, hd, h⟩ := exists_sublevel_bound_of_test (by omega : 0 < n) hl
    (in_family_pucci_max hl hlL).1 hR (by positivity) hw hJ hlow hi hb hoff hc
  exact ⟨d, 2 * M, hd, by positivity, h⟩

end EndpointFN.Foundation

end
