module

public import EndpointFN.Foundation.SubcriticalABP
public import EndpointFN.Frozen.HomogeneousSolution
import EndpointFN.Foundation.BoundaryBarriers
import EndpointFN.Foundation.DirichletRhs
import EndpointFN.Foundation.PerronTest
import EndpointFN.Foundation.PucciFamily
import EndpointFN.Foundation.PucciHarnack
import EndpointFN.Foundation.RhsOrder
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Local Pucci replacement at a point of controlled averages

The homogeneous replacement lies between the boundary lower bound and
the original solution. Apply the subcritical estimate to their difference,
and Harnack to the replacement shifted by the boundary lower bound.
-/

public section

open Set Metric

namespace EndpointFN.Foundation

variable {n : ℕ} {l L : ℝ}

/-- Vertical translations preserve both homogeneous viscosity inequalities. -/
theorem homogeneous_solution_add_const {U : Set (Point n)} {F : Sym n → ℝ}
    {u : Point n → ℝ} (hu : homogeneous_solution F U u) (a : ℝ) :
    homogeneous_solution F U (fun x => u x + a) := by
  refine ⟨hu.1, hu.2.1.add continuousOn_const, ?_⟩
  intro x hx v hv H hH
  have h := hu.2.2 x hx _ (hv.add contDiffAt_const) H (has_hessian_add_const hH (-a))
  have he : u - (fun y => v y + -a) = (fun y => u y + a) - v := by
    funext y
    simp only [Pi.sub_apply]
    ring
  rwa [he] at h

/-- The subcritical estimate controls the replacement error on the whole ball.
The opposite difference satisfies the ordinary homogeneous upper inequality. -/
theorem exists_pucci_replacement_of_controlled_average
    (hn : 2 ≤ n) (hl : 0 < l) (hlL : l ≤ L) :
    ∃ q : ℝ, 1 < q ∧ q < n ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (y z : Point n) (R t b : ℝ) (f u : Point n → ℝ), 0 < R → 0 < t →
      Continuous f → (∀ x, 0 ≤ f x) → z ∈ ball y (2 * R) →
      z ∉ high_average (fun x => f x ^ q) (t ^ q) →
      ContinuousOn u (closedBall y R) →
      ordinary_subsolution_rhs (pucci L l) (ball y R) u (-f) →
      ordinary_supersolution_rhs (pucci L l) (ball y R) u (-f) →
      (∀ x ∈ frontier (ball y R), b ≤ u x) →
      ∃ h : Point n → ℝ, homogeneous_solution (pucci L l) (ball y R) h ∧
        (∀ x ∈ closedBall y R, b ≤ h x ∧ h x ≤ u x ∧ u x - h x ≤ C * R ^ 2 * t) ∧
        ordinary_subsolution (pucci L l) (ball y R) (h - u) := by
  obtain ⟨q, hq, hqn, C, hC, habp⟩ := exists_subcritical_abp hn hl hlL
  refine ⟨q, hq, hqn, C, hC, ?_⟩
  intro y z R t b f u hR ht hc hf hz hgood huc hu hu' hb
  have hn' : 0 < n := by omega
  have hF := in_family_pucci_max (n := n) hl hlL
  have hcl := closure_ball y hR.ne'
  have hk : IsCompact (closure (ball y R)) := by rw [hcl]; exact isCompact_closedBall _ _
  have huc' : ContinuousOn u (closure (ball y R)) := by rwa [hcl]
  obtain ⟨h, hhc, hh, hh', he, _⟩ := exists_ordinary_dirichlet_rhs hn' hl hF hR
    (g := 0) continuousOn_const (huc'.mono frontier_subset_closure)
  have hhc' : ContinuousOn h (closure (ball y R)) := by rwa [hcl]
  have hhom : homogeneous_solution (pucci L l) (ball y R) h :=
    ⟨hh.1, hh.2.1, fun x hx v hv H hH =>
      ⟨hh.2.2 x hx v hv H hH, hh'.2.2 x hx v hv H hH⟩⟩
  have hbsub : ordinary_subsolution_rhs (pucci L l) (ball y R) (fun _ => b) 0 := by
    apply ordinary_subsolution_rhs_of_has_hessian hF.1 hl.le isOpen_ball
    intro x _
    refine ⟨0, ?_, hF.2.ge⟩
    simpa only [zero_apply, add_zero] using has_hessian_affine (0 : Point n →L[ℝ] ℝ) b x
  have hlow := ordinary_rhs_comparison hn' hl hlL hF.1 hk hbsub hh'
    continuousOn_const continuousOn_const continuousOn_const hhc' (fun _ _ => le_rfl)
    (fun x hx => (hb x hx).trans_eq (he hx).symm)
  have hle := ordinary_rhs_comparison hn' hl hlL hF.1 hk hh hu'
    continuousOn_const hc.neg.continuousOn hhc' huc'
    (fun x _ => neg_nonpos.mpr (hf x)) (fun _ hx => (he hx).le)
  rw [hcl] at hlow hle
  have hdiff := pucci_difference_rhs hn' hl hlL hF.1 hu hh' hc.neg.continuousOn continuousOn_const
  rw [sub_zero] at hdiff
  have hbound := habp y z R t f (u - h) hR ht hc hf hz hgood (huc.sub hhc) hdiff
    (fun _ hx => sub_nonpos.mpr (he hx).ge)
  have hrev := pucci_difference_rhs hn' hl hlL hF.1 hh hu' continuousOn_const hc.neg.continuousOn
  rw [zero_sub, neg_neg] at hrev
  refine ⟨h, hhom, fun x hx => ⟨hlow x hx, hle x hx, hbound x hx⟩, hrev.1, hrev.2.1, ?_⟩
  intro x hx v hv H hH hm
  exact (hf x).trans (hrev.2.2 x hx v hv H hH hm)

/-- At a lower quadratic contact the replacement is bounded at scale M r²
on the smaller ball, while the error is bounded at scale t r². -/
theorem exists_local_pucci_replacement (hn : 2 ≤ n) (hl : 0 < l) (hlL : l ≤ L) :
    ∃ q : ℝ, 1 < q ∧ q < n ∧ ∃ C : ℝ, 1 ≤ C ∧
      ∀ (y z : Point n) (r t M : ℝ) (f u : Point n → ℝ), 0 < r → 0 < t → 0 < M →
      Continuous f → (∀ x, 0 ≤ f x) → z ∈ ball y r →
      z ∉ high_average (fun x => f x ^ q) (t ^ q) →
      ContinuousOn u (closedBall y (512 * r)) →
      ordinary_subsolution_rhs (pucci L l) (ball y (512 * r)) u (-f) →
      ordinary_supersolution_rhs (pucci L l) (ball y (512 * r)) u (-f) →
      u y = 0 → (∀ x ∈ closedBall y (512 * r), -(M / 2) * ‖x - y‖ ^ 2 ≤ u x) →
      ∃ h : Point n → ℝ, homogeneous_solution (pucci L l) (ball y (512 * r)) h ∧
        (∀ x ∈ closedBall y (64 * r), |h x| ≤ C * M * r ^ 2) ∧
        (∀ x ∈ closedBall y (64 * r), 0 ≤ u x - h x ∧ u x - h x ≤ C * t * r ^ 2) ∧
        ordinary_subsolution (pucci L l) (ball y (64 * r)) (h - u) := by
  obtain ⟨q, hq, hqn, A, hA, hrep⟩ := exists_pucci_replacement_of_controlled_average hn hl hlL
  obtain ⟨H, hH, hharnack⟩ := exists_pucci_harnack hn hl hlL
  let C := 1 + (512 : ℝ) ^ 2 * (1 + H + A)
  have hC : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  have hC₀ : (512 : ℝ) ^ 2 ≤ C := by unfold C; linarith only [hH, hA]
  have hC₁ : H * 512 ^ 2 ≤ C := by unfold C; linarith only [hA]
  have hC₂ : A * 512 ^ 2 ≤ C := by unfold C; linarith only [hH]
  refine ⟨q, hq, hqn, C, hC, ?_⟩
  intro y z r t M f u hr ht hM hc hf hz hgood huc hu hu' hy hlow
  let b := M * (512 * r) ^ 2
  have hR : 0 < 512 * r := by positivity
  have hb : 0 < b := mul_pos hM (sq_pos_of_pos hR)
  have hbnd (x) (hx : x ∈ frontier (ball y (512 * r))) : -b ≤ u x := by
    rw [frontier_ball _ hR.ne'] at hx
    have h := hlow x (sphere_subset_closedBall hx)
    rw [← dist_eq_norm, mem_sphere.mp hx] at h
    unfold b at hb ⊢
    linarith only [h, hb]
  obtain ⟨h, heq, hbounds, hsub⟩ := hrep y z (512 * r) t (-b) f u hR ht hc hf
    (ball_subset_ball (by linarith only [hr]) hz) hgood huc hu hu' hbnd
  have hnonneg (x) (hx : x ∈ ball y (512 * r)) : 0 ≤ h x + b :=
    neg_le_iff_add_nonneg.mp (hbounds x (ball_subset_closedBall hx)).1
  have hsmall := hharnack y _ _ hR (homogeneous_solution_add_const heq b) hnonneg
  rw [show 512 * r / 8 = 64 * r by ring] at hsmall
  have hyh : h y ≤ 0 := (hbounds y (mem_closedBall_self hR.le)).2.1.trans_eq hy
  have hrad : 64 * r ≤ 512 * r := by linarith only [hr]
  have hscale : b ≤ C * M * r ^ 2 := by
    calc
      _ = (512 : ℝ) ^ 2 * M * r ^ 2 := by unfold b; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₀ hM.le) (sq_nonneg _)
  refine ⟨h, heq, ?_, ?_, restrict_ordinary_subsolution hsub isOpen_ball (ball_subset_ball hrad)⟩
  · intro x hx
    refine abs_le.mpr ⟨(neg_le_neg hscale).trans
      (hbounds x (closedBall_subset_closedBall hrad hx)).1, ?_⟩
    calc
      h x ≤ h x + b := le_add_of_nonneg_right hb.le
      _ ≤ H * (h y + b) := hsmall x hx
      _ ≤ H * b := mul_le_mul_of_nonneg_left (add_le_of_nonpos_left hyh) hH.le
      _ = H * 512 ^ 2 * M * r ^ 2 := by unfold b; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁ hM.le) (sq_nonneg _)
  · intro x hx
    obtain ⟨hle, herr⟩ := (hbounds x (closedBall_subset_closedBall hrad hx)).2
    refine ⟨sub_nonneg.mpr hle, herr.trans ?_⟩
    calc
      _ = A * 512 ^ 2 * t * r ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₂ ht.le) (sq_nonneg _)

end EndpointFN.Foundation

end
