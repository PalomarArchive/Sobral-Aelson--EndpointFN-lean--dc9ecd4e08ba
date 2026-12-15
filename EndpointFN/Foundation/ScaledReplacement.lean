module

public import EndpointFN.Frozen.InFamily
public import EndpointFN.Frozen.HomogeneousSolution
import EndpointFN.Foundation.Dirichlet
import EndpointFN.Foundation.Pucci
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Dirichlet replacement after subtracting an affine function and scaling

Only the trace of the scaled function enters this existence proof.
The right hand side is used later in comparison.
-/

public section

open Set Metric
open scoped RealInnerProductSpace
namespace EndpointFN.Foundation

variable {n : ℕ} {l L : ℝ} {F : Sym n → ℝ} {u v : Point n → ℝ} {x : Point n}

theorem exists_bounded_replacement (hn : 2 ≤ n) (hl : 0 < l) (hF : in_family l L F)
    (hv : ContinuousOn v (frontier (ball 0 1))) :
    ∃ h : Point n → ℝ, ContinuousOn h (closedBall 0 1) ∧
      (∃ M : ℝ, ∀ z ∈ ball 0 1, |h z| ≤ M) ∧
      homogeneous_solution F (ball 0 1) h ∧ EqOn v h (frontier (ball 0 1)) := by
  obtain ⟨h,hc,hs,he⟩ := exists_homogeneous_dirichlet (by omega) hl hF hv
  obtain ⟨M,hM⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hc
  exact ⟨h,hc,⟨M,fun z hz => by simpa only [Real.norm_eq_abs] using hM z (ball_subset_closedBall hz)⟩, hs, he.symm⟩

theorem exists_scaled_replacement (hn : 2 ≤ n) (hl : 0 < l) (hF : in_family l L F)
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hu : ContinuousOn u (closedBall x R)) (a : ℝ) (b : Point n) :
    let T := fun y : Point n => x + r • y
    let w := fun y => u (T y) - (a + ⟪b, T y⟫)
    let G := fun X : Sym n => r ^ 2 * F ((r ^ 2)⁻¹ • X)
    in_family l L G ∧ ContinuousOn w (closedBall 0 1) ∧
    ∃ h : Point n → ℝ, ContinuousOn h (closedBall 0 1) ∧
      (∃ M : ℝ, ∀ z ∈ ball 0 1, |h z| ≤ M) ∧
      homogeneous_solution G (ball 0 1) h ∧ EqOn w h (frontier (ball 0 1)) := by
  intro T w G
  have hT : Continuous T := continuous_const.add (continuous_id.const_smul r)
  have hmap : MapsTo T (closedBall 0 1) (closedBall x R) := by
    intro y hy
    have hy' : ‖y‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using hy
    rw [mem_closedBall, show T y = x + r • y from rfl, dist_eq_norm, add_sub_cancel_left,
        norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact (mul_le_of_le_one_right hr.le hy').trans hrR
  have hw : ContinuousOn w (closedBall 0 1) :=
    (hu.comp hT.continuousOn hmap).sub (continuous_const.add (continuous_const.inner hT)).continuousOn
  have hb : frontier (ball (0 : Point n) 1) ⊆ closedBall 0 1 := by
    rw [← closure_ball _ one_ne_zero]
    exact frontier_subset_closure
  have hG : in_family l L G := in_family_rescale hF (sq_pos_of_pos hr)
  exact ⟨hG, hw, exists_bounded_replacement hn hl hG (hw.mono hb)⟩

end EndpointFN.Foundation
end
