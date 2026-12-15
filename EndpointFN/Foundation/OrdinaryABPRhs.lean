module

public import EndpointFN.Foundation.SupConvolutionRhs
public import EndpointFN.Foundation.Subgrad
public import EndpointFN.Frozen.InFamily
import EndpointFN.Foundation.ContactBall
import EndpointFN.Foundation.ContactDeterminant
import EndpointFN.Foundation.PerronTranslation
import EndpointFN.Foundation.Quadratic
import EndpointFN.Foundation.SemiconvexJet
import EndpointFN.Foundation.SmoothExpansion
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-! # The ordinary ABP estimate on closed balls with continuous source

Use a sup-convolution on the closed ball and add a small positive quadratic
to its values. The operator change pays for the loss in the translated source.
The determinant is only needed at affine contacts above the boundary bound,
where the maximizing translates remain interior. The resulting constant is
uniform in the ball, test point, operator, and data.
-/

public section

open Set Metric Filter MeasureTheory PLaplacian
open scoped Topology RealInnerProductSpace ENNReal

namespace EndpointFN.Foundation

variable {n : ℕ} {l L r b c ε : ℝ} {F : Sym n → ℝ} {x : Point n} {U : Set (Point n)}
  {q w u g : Point n → ℝ} {J : Point n → Sym n}

/-- At almost every point of the open set where the source inequality holds,
an upper affine contact gives the determinant bound in terms of the residual. -/
theorem ae_det_of_upper_contact_rhs (hl : 0 < l) (hF : elliptic l L F)
    (hq : ConvexOn ℝ univ q)
    (hu : ordinary_subsolution_rhs F U (fun y => q y - c * ‖y‖ ^ 2) g)
    (hg : ContinuousOn g U) (hw : ContDiff ℝ 2 w) (hJ : ∀ y, has_hessian w y (J y)) :
    let f := fun y => q y - c * ‖y‖ ^ 2 - w y
    let P := fun y => subgradSel q y - (2 * c) • y - gradient w y
    ∀ᵐ y ∂(volume : Measure (Point n)), y ∈ U →
      (∀ᶠ t in 𝓝 y, f t ≤ f y + ⟪P y, t - y⟫) →
        DifferentiableAt ℝ P y ∧
          |(fderiv ℝ P y).det| ≤ (l⁻¹ * max (F (J y) - g y) 0) ^ n := by
  intro f P
  filter_upwards [ae_semiconvex_jet hq c] with y hj
  intro hy hcontact
  obtain ⟨A, hd, hA, ha⟩ := hj
  have hP : HasFDerivAt P (A - fderiv ℝ (gradient w) y) y :=
    hd.sub ((contDiff_gradient_two hw).differentiable (by norm_num) y).hasFDerivAt
  have hshift : elliptic l L (fun X => F X - g y) := by
    refine ⟨hF.1.sub continuous_const, fun X Y => ?_⟩
    simpa only [sub_sub_sub_cancel_right] using hF.2 X Y
  refine ⟨hP.differentiableAt, ?_⟩
  rw [hP.fderiv, ← smooth_matrix_eq hw (hJ y)]
  apply abs_det_sub_le_of_elliptic hshift hl hA (smooth_gradient_symm hw y)
  · exact peano_order_of_affine_contact ha (fun _ h => smooth_peano hw y h) hcontact
  · apply sub_nonneg.mpr
    apply peano_subsolution_sign_rhs hF.1 hu hg hy (subgradSel q y - (2 * c) • y) hA
    intro η hη
    exact (ha η hη).mono fun _ h => (abs_le.mp h).2

/-- Choose a negative quadratic whose size is controlled on the ball and
whose operator value is uniformly negative. -/
private theorem exists_small_negative_quadratic (hn : 0 < n) (hl : 0 < l)
    (hF : in_family l L F) (x : Point n) (r : ℝ) (hε : 0 < ε) :
    ∃ (w : Point n → ℝ) (H : Sym n) (δ : ℝ), 0 < δ ∧ ContDiff ℝ 2 w ∧
      (∀ y, has_hessian w y H) ∧ F H ≤ -δ ∧
      ∀ y ∈ closedBall x r, -ε ≤ w y ∧ w y ≤ 0 := by
  obtain ⟨a, ha, hsmall⟩ := exists_pos_mul_lt hε (r ^ 2)
  refine ⟨fun y => -a * ‖y - x‖ ^ 2, (2 * -a) • (1 : Sym n), l * (2 * a * n),
    by positivity, contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ), ?_, ?_, ?_⟩
  · intro y
    simpa only [sub_add_cancel] using has_hessian_translate (has_hessian_quadratic (-a) (y - x)) x
  · have h := elliptic_shift_upper hF.1 0 (show 0 ≤ 2 * a by positivity)
    rw [hF.2, zero_sub, zero_sub] at h
    rw [mul_neg, neg_smul]
    exact le_neg.mpr h
  · intro y hy
    have hd : ‖y - x‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using hy
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hd 2) ha.le
    exact ⟨by linarith only [h, hsmall], mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le)
      (sq_nonneg _)⟩

/-- An upper approximation whose determinant at high contacts is controlled
by the negative part of the original source. -/
theorem exists_contact_approximation_rhs (hn : 0 < n) (hl : 0 < l) (hF : in_family l L F)
    (hr : 0 < r) (hg : ContinuousOn g (closedBall x r)) (hu : ContinuousOn u (closedBall x r))
    (hs : ordinary_subsolution_rhs F (ball x r) u g) (hb : ∀ y ∈ sphere x r, u y ≤ b)
    (hε : 0 < ε) :
    ∃ (W : Point n → ℝ) (P : Point n → Point n) (A : ℝ),
      0 ≤ A ∧ ContinuousOn W (closedBall x r) ∧
      (∀ y ∈ closedBall x r, u y ≤ W y ∧ W y ≤ u y + ε) ∧
      (∀ y ∈ closedBall x r, ∀ t ∈ closedBall x r,
        W y + ⟪P y, t - y⟫ - A * ‖t - y‖ ^ 2 ≤ W t) ∧
      ∀ᵐ y ∂volume.restrict (ball x r),
        (b + ε < W y ∧ ∀ t ∈ closedBall x r, W t ≤ W y + ⟪P y, t - y⟫) →
          DifferentiableAt ℝ P y ∧
            |(fderiv ℝ P y).det| ≤ (l⁻¹ * max (-g y) 0) ^ n := by
  obtain ⟨w, J, δ, hδ, hw, hJ, hneg, hsize⟩ :=
    exists_small_negative_quadratic hn hl hF x r (half_pos hε)
  obtain ⟨q, c, hc, hq, hclose, hsub⟩ :=
    exists_semiconvex_subsolution_rhs_above hr hu hg hs hb (half_pos hε) hδ
  obtain ⟨M, hM, hsup⟩ :=
    smooth_upper_support hw (isCompact_closedBall x r) (convex_closedBall x r)
  let W := fun y => q y - c * ‖y‖ ^ 2 - w y
  let P := fun y => subgradSel q y - (2 * c) • y - gradient w y
  have hW : Continuous W :=
    ((convex_continuous hq).sub (continuous_const.mul (continuous_norm.pow 2))).sub hw.continuous
  refine ⟨W, P, c + M, add_nonneg hc.le hM, hW.continuousOn, ?_, ?_, ?_⟩
  · intro y hy
    unfold W
    constructor
    · linarith only [(hclose y hy).1, (hsize y hy).2]
    · linarith only [(hclose y hy).2, (hsize y hy).1]
  · intro y hy t ht
    unfold W P
    rw [inner_sub_left]
    linarith only [hsup y hy t ht, semiconvex_lower_support hq c y t]
  have hdet := ae_det_of_upper_contact_rhs hl hF.1 hq hsub
    ((hg.mono (inter_subset_left.trans ball_subset_closedBall)).sub continuousOn_const)
    hw (J := fun _ => J) hJ
  filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hdet] with y hy hd
  rintro ⟨hhigh, hcontact⟩
  have hqhigh : b < q y - c * ‖y‖ ^ 2 := by
    unfold W at hhigh
    linarith only [hhigh, (hsize y (ball_subset_closedBall hy)).1, hε]
  obtain ⟨hdiff, hle⟩ := hd ⟨hy, hqhigh⟩
    ((isOpen_ball.eventually_mem hy).mono fun t ht => hcontact t (ball_subset_closedBall ht))
  have hres : F J - (g y - δ) ≤ -g y := by linarith only [hneg]
  exact ⟨hdiff, hle.trans (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (max_le_max hres le_rfl) (by positivity)) n)⟩

/-- The unnormalized n-norm is taken over the open ball. The same constant
works for all points of the closed ball and all positive radii. -/
theorem exists_ordinary_abp_rhs (hn : 2 ≤ n) (hl : 0 < l) (_hlL : l ≤ L) :
    ∃ K : ℝ, 0 < K ∧ ∀ F : Sym n → ℝ, in_family l L F →
      ∀ (x : Point n) (r b : ℝ) (u g : Point n → ℝ), 0 < r →
      ContinuousOn g (closedBall x r) → ContinuousOn u (closedBall x r) →
      ordinary_subsolution_rhs F (ball x r) u g → (∀ y ∈ sphere x r, u y ≤ b) →
      ∀ z ∈ closedBall x r, u z ≤ b + K * r * (eLpNorm (fun y => max (-g y) 0)
        (ENNReal.ofReal (n : ℝ)) (volume.restrict (ball x r))).toReal := by
  have hn' : 0 < n := by omega
  obtain ⟨K, hK, hest⟩ := exists_contact_bound_closedBall hn' (inv_pos.mpr hl)
  refine ⟨K, hK, ?_⟩
  intro F hF x r b u g hr hg hu hs hb z hz
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨W, P, A, hA, hc, hclose, hlow, hdet⟩ :=
    exists_contact_approximation_rhs hn' hl hF hr hg hu hs hb hε
  have hb' (y) (hy : y ∈ sphere x r) : W y ≤ b + ε :=
    (hclose y (sphere_subset_closedBall hy)).2.trans (add_le_add_left (hb y hy) _)
  have h := hest x r W P A (b + ε) (fun y => -g y) hr hA hc hlow hb' hg.neg hdet z hz
  rw [add_right_comm] at h
  exact (hclose z hz).1.trans h

end EndpointFN.Foundation

end
