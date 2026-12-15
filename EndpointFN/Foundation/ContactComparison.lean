module

public import EndpointFN.Foundation.SymmetricJet
public import EndpointFN.Frozen.Elliptic
import EndpointFN.Foundation.SmoothExpansion
import EndpointFN.Foundation.SemiconvexJet
import EndpointFN.Foundation.ContactDeterminant
import EndpointFN.Foundation.ContactVolume

/-! # Ball comparison from almost everywhere Peano inequalities -/

public section

open Set Filter MeasureTheory Metric
open scoped Topology RealInnerProductSpace

namespace EndpointFN.Foundation

variable {n : ℕ} {l L : ℝ} {F : Sym n → ℝ}
  {x : Point n} {r M b : ℝ} {u w : Point n → ℝ} {P : Point n → Point n}
  {W : Point n → Sym n}

/-- A lower supporting quadratic at every point together with the equation
at almost every second-order expansion suffices for comparison. -/
theorem center_le_of_ae_peano (hn : 0 < n) (hl : 0 < l) (hF : elliptic l L F)
    (hr : 0 < r) (hu : ContinuousOn u (closedBall x r))
    (hM : 0 ≤ M) (hs : ∀ y ∈ closedBall x r, ∀ z ∈ closedBall x r,
      u y + ⟪P y, z-y⟫ - M * ‖z-y‖^2 ≤ u z)
    (hj : ∀ᵐ y ∂volume.restrict (ball x r), ∃ A : Point n →L[ℝ] Point n,
      HasFDerivAt P A y ∧ ∃ hA : ∀ v z, ⟪A v,z⟫ = ⟪A z,v⟫,
        0 ≤ F (matrixOfSymmetric A hA) ∧
        ∀ ε > 0, ∀ᶠ z in 𝓝 y, |u z - u y - ⟪P y,z-y⟫ -
          (1/2 : ℝ) * ⟪A (z-y),z-y⟫| ≤ ε * ‖z-y‖^2)
    (hw : ContDiff ℝ 2 w) (hW : ∀ z, has_hessian w z (W z))
    (hneg : ∀ z ∈ ball x r, F (W z) ≤ 0)
    (hb : ∀ y ∈ sphere x r, u y - w y ≤ b) :
    u x - w x ≤ b := by
  obtain ⟨C, _, h⟩ := exists_contact_bound hn hr (inv_nonneg.mpr hl.le)
  obtain ⟨N, hN, hw'⟩ := smooth_upper_support hw (isCompact_closedBall x r)
    (convex_closedBall x r)
  have hest := h x (fun y => u y - w y) (P - gradient w) (M+N) b
    (fun _ => 0) (add_nonneg hM hN) (hu.sub hw.continuous.continuousOn) (by
      intro y hy z hz
      rw [Pi.sub_apply, inner_sub_left]
      linarith only [hs y hy z hz, hw' y hy z hz]) hb continuousOn_const
  have hzero : (fun _ : Point n => max (0 : ℝ) 0) = 0 := by funext; simp
  rw [hzero, eLpNorm_zero, ENNReal.toReal_zero, mul_zero, add_zero] at hest
  apply hest
  filter_upwards [ae_restrict_mem measurableSet_ball, hj] with y hy hjet
  obtain ⟨A, hd, hA, hpos, ha⟩ := hjet
  intro hc
  have hD := hd.sub ((contDiff_gradient_two hw).differentiable (by norm_num) y).hasFDerivAt
  refine ⟨hD.differentiableAt, ?_⟩
  have hle := peano_order_of_affine_contact ha (fun _ h => smooth_peano hw y h)
    ((isOpen_ball.eventually_mem hy).mono fun z hz => hc z (ball_subset_closedBall hz))
  have hdet := abs_det_sub_le_of_elliptic hF hl hA (smooth_gradient_symm hw y) hle hpos
  rw [smooth_matrix_eq hw (hW y), max_eq_right (hneg y hy)] at hdet
  rw [hD.fderiv, max_self]
  exact hdet

end EndpointFN.Foundation
end
