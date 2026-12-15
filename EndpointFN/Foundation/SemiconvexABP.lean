module

public import EndpointFN.Foundation.PerronBasic
public import EndpointFN.Foundation.Subgrad
import EndpointFN.Foundation.ContactDeterminant
import EndpointFN.Foundation.ContactVolume
import EndpointFN.Foundation.PeanoSign
import EndpointFN.Foundation.SemiconvexJet
import EndpointFN.Foundation.SmoothExpansion
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Center estimate for a semiconvex subsolution against a smooth function

The estimate is uniform in the semiconvexity constant. The determinant cost
involves only the positive part of the smooth test operator.
-/

public section

open Set Filter Metric MeasureTheory PLaplacian
open scoped Topology RealInnerProductSpace ContDiff ENNReal

namespace EndpointFN.Foundation

variable {n : ℕ} {l L : ℝ} {F : Sym n → ℝ}
  {x : Point n} {r c : ℝ} {q w : Point n → ℝ} {W : Point n → Sym n}

theorem ae_det_of_upper_contact (hl : 0 < l) (hF : elliptic l L F)
    (hq : ConvexOn ℝ univ q)
    (hu : ordinary_subsolution F (ball x r) (fun y => q y - c * ‖y‖ ^ 2))
    (hw : ContDiff ℝ 2 w) (hW : ∀ z, has_hessian w z (W z)) :
    let f := fun y => q y - c * ‖y‖^2 - w y
    let P := fun y => subgradSel q y - (2*c) • y - gradient w y
    ∀ᵐ y ∂volume.restrict (ball x r),
      (∀ z ∈ closedBall x r, f z ≤ f y + ⟪P y,z-y⟫) →
        DifferentiableAt ℝ P y ∧ |(fderiv ℝ P y).det| ≤ (l⁻¹ * max (F (W y)) 0)^n := by
  intro f P
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_restrict_of_ae (ae_semiconvex_jet hq c)] with y hy hj
  obtain ⟨A, hd, hA, ha⟩ := hj
  have hP : HasFDerivAt P (A - fderiv ℝ (gradient w) y) y :=
    hd.sub ((contDiff_gradient_two hw).differentiable (by norm_num) y).hasFDerivAt
  intro hcontact
  refine ⟨hP.differentiableAt, ?_⟩
  rw [hP.fderiv, ← smooth_matrix_eq hw (hW y)]
  apply abs_det_sub_le_of_elliptic hF hl hA (smooth_gradient_symm hw y)
  · apply peano_order_of_affine_contact ha (fun _ h => smooth_peano hw y h)
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    exact hcontact z (ball_subset_closedBall hz)
  · apply peano_subsolution_sign hF.1 hu hy (subgradSel q y - (2*c) • y) hA
    intro ε hε
    exact (ha ε hε).mono fun _ h => (abs_le.mp h).2

theorem semiconvex_abp (hn : 0 < n) (hl : 0 < l) (hF : elliptic l L F) :
    ∀ r : ℝ, 0 < r → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x : Point n) (q : Point n → ℝ) (c : ℝ), 0 < c → ConvexOn ℝ univ q →
        ordinary_subsolution F (ball x r) (fun y => q y - c * ‖y‖ ^ 2) →
        ∀ (w : Point n → ℝ) (W : Point n → Sym n),
          ContDiff ℝ ∞ w → Continuous W → (∀ z, has_hessian w z (W z)) →
          ∀ b : ℝ, (∀ y ∈ sphere x r, (q y - c * ‖y‖ ^ 2) - w y ≤ b) →
            (q x - c * ‖x‖ ^ 2) - w x ≤ b + C * (eLpNorm (fun y => max (F (W y)) 0)
              (ENNReal.ofReal (n : ℝ)) (volume.restrict (ball x r))).toReal := by
  intro r hr
  obtain ⟨C, hC, h⟩ := exists_contact_bound hn hr (inv_nonneg.mpr hl.le)
  refine ⟨C, hC.le, ?_⟩
  intro x q c hc hq hu w W hw hW hH b hb
  have hw' : ContDiff ℝ 2 w := hw.of_le (by simp)
  obtain ⟨M, hM, hs⟩ := smooth_upper_support hw' (isCompact_closedBall x r)
    (convex_closedBall x r)
  have hf : Continuous (fun y => q y - c * ‖y‖^2 - w y) :=
    ((convex_continuous hq).sub (continuous_const.mul (continuous_norm.pow 2))).sub hw.continuous
  refine h x _ _ (c+M) b (fun z => F (W z)) (add_nonneg hc.le hM)
    hf.continuousOn ?_ hb (hF.1.comp hW).continuousOn (ae_det_of_upper_contact hl hF hq hu hw' hH)
  intro y hy z hz
  rw [inner_sub_left]
  linarith only [hs y hy z hz, semiconvex_lower_support hq c y z]

end EndpointFN.Foundation
end
