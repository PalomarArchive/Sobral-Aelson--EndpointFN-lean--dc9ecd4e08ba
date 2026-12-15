module

public import EndpointFN.Foundation.PucciExpansion
import EndpointFN.Foundation.Viscosity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Local expansion under a quadratic size bound

After the interior quadratic estimate, evaluate in the direction of the
slope at distance r. The size bound and the quadratic remainder both
contribute at most a structural multiple of M r² there.
-/

public section

open Metric Set
open scoped RealInnerProductSpace

namespace EndpointFN.Foundation

variable {n : ℕ} {l L : ℝ}

private theorem slope_norm_bound {y z p : Point n} {r M D : ℝ} {h : Point n → ℝ}
    (hr : 0 < r) (hM : 0 < M) (hD : 0 < D) (hz : z ∈ closedBall y r)
    (hb : ∀ x ∈ closedBall y (64*r), |h x| ≤ M * r^2)
    (he : ∀ w ∈ closedBall y (2*r), |h w - h z - ⟪p, w-z⟫| ≤ D*M*‖w-z‖^2) :
    ‖p‖ ≤ (D+2)*M*r := by
  by_cases hp : p = 0
  · rw [hp, norm_zero]
    positivity
  have hpn : 0 < ‖p‖ := norm_pos_iff.mpr hp
  let w := z + (r / ‖p‖) • p
  have hw : ‖w-z‖ = r := by
    rw [show w-z = (r / ‖p‖) • p by simp [w], norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hr hpn), div_mul_cancel₀ _ hpn.ne']
  have hi : ⟪p, w-z⟫ = r * ‖p‖ := by
    rw [show w-z = (r / ‖p‖) • p by simp [w], real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    field_simp
  have hw' : w ∈ closedBall y (2*r) := by
    rw [mem_closedBall]
    linarith only [mem_closedBall.mp hz, dist_triangle w z y,
      show dist w z = r by rw [dist_eq_norm, hw]]
  have h₁ := (abs_le.mp (hb w (closedBall_subset_closedBall (by linarith only [hr]) hw'))).2
  have h₂ := (abs_le.mp (hb z (closedBall_subset_closedBall (by linarith only [hr]) hz))).1
  have h₃ := (abs_le.mp (he w hw')).1
  rw [hw, hi] at h₃
  apply le_of_mul_le_mul_left _ hr
  linarith only [h₁, h₂, h₃]

/-- Local slopes and quadratic remainders for a maximal Pucci solution whose
size on the intermediate ball is bounded by M r². -/
theorem exists_pucci_local_expansion (hn : 2 ≤ n) (hl : 0 < l) (hlL : l < L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (y : Point n) (r M : ℝ) (h : Point n → ℝ), 0 < r → 0 < M →
      homogeneous_solution (pucci L l) (ball y (512*r)) h →
      (∀ x ∈ closedBall y (64*r), |h x| ≤ M*r^2) →
      ∀ z ∈ closedBall y r, ∃ p : Point n, ‖p‖ ≤ C*M*r ∧
        ∀ w ∈ closedBall y (2*r), |h w - h z - ⟪p, w-z⟫| ≤ C*M*‖w-z‖^2 := by
  obtain ⟨D, hD, hquad⟩ := exists_pucci_quadratic_expansion hn hl hlL
  refine ⟨D+2, by linarith only [hD], ?_⟩
  intro y r M h hr hM hu hb z hz
  have hsub : ball z (56*r) ⊆ closedBall y (64*r) :=
    (ball_subset_ball' (by linarith only [mem_closedBall.mp hz, hr])).trans ball_subset_closedBall
  have hs := restrict_homogeneous hu isOpen_ball
    (hsub.trans (closedBall_subset_ball (by linarith only [hr])))
  have hq := (hquad z (56*r) h (M*r^2) (by positivity) (by positivity)
    hs (fun _ hx => hb _ (hsub hx))).2
  have he (w) (hw : w ∈ closedBall y (2*r)) :
      |h w - h z - ⟪gradient h z, w-z⟫| ≤ D*M*‖w-z‖^2 := by
    have hw' : w ∈ ball z (56*r/16) := by
      rw [mem_ball]
      linarith only [hr, mem_closedBall.mp hw, mem_closedBall.mp hz,
        dist_triangle w y z, dist_comm y z]
    refine (hq w hw').trans ?_
    rw [dist_eq_norm]
    field_simp
    nlinarith only [show 0 ≤ D*M*‖w-z‖^2 by positivity]
  refine ⟨gradient h z, slope_norm_bound hr hM hD hz hb he, fun w hw => (he w hw).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num)) hM.le) (sq_nonneg _)

end EndpointFN.Foundation

end
