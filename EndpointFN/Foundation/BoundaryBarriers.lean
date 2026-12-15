module

public import EndpointFN.Foundation.PerronBasic
public import EndpointFN.Frozen.InFamily
import EndpointFN.Foundation.Maximum
import EndpointFN.Foundation.Quadratic
import EndpointFN.Foundation.ClassicalContact
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Smooth supersolutions and affine barriers on the sphere -/

public section

open Set Filter Metric
open scoped Topology RealInnerProductSpace

namespace EndpointFN.Foundation

variable {n : ℕ} {l L : ℝ} {F : Sym n → ℝ} {U : Set (Point n)}
  {u v φ : Point n → ℝ}

/-- Only the upper test clause of the viscosity equation is needed. -/
theorem ordinary_subsolution_le_smooth (hn : 0 < n) (hl : 0 < l) (hF : elliptic l L F)
    (hk : IsCompact (closure U)) (hu : ordinary_subsolution F U u)
    (huc : ContinuousOn u (closure U)) (hvc : ContinuousOn v (closure U))
    (hv : ContDiffOn ℝ 2 v U) (hs : ∀ x ∈ U, ∃ H, has_hessian v x H ∧ F H ≤ 0)
    (hb : ∀ x ∈ frontier U, u x ≤ v x) :
    ∀ x ∈ closure U, u x ≤ v x := by
  intro a ha
  apply sub_nonpos.mp
  refine le_zero_of_no_quadratic_max hk (huc.sub hvc) (fun x hx => sub_nonpos.mpr (hb x hx))
    ?_ a ha
  intro c hc x hx hm
  obtain ⟨H, hH, hle⟩ := hs x hx
  have hd : ContDiff ℝ 2 (fun y : Point n => c * ‖y‖ ^ 2) :=
    contDiff_const.mul (contDiff_id.norm_sq ℝ)
  have ht := hu.2.2 x hx _ ((hv.contDiffAt (hu.1.mem_nhds hx)).sub hd.contDiffAt)
    _ (has_hessian_sub hH (has_hessian_quadratic c x))
  have he : u - (fun y => v y - c * ‖y‖ ^ 2) = fun y => (u - v) y + c * ‖y‖ ^ 2 := by
    funext y
    simp only [Pi.sub_apply]
    ring
  rw [he] at ht
  have hq := elliptic_shift_upper hF H (show 0 ≤ 2*c by positivity)
  have hp : 0 < l * ((2*c) * (n : ℝ)) := by positivity
  linarith only [hq, hp, ht hm, hle]

theorem has_hessian_affine (A : Point n →L[ℝ] ℝ) (b : ℝ) (x : Point n) :
    has_hessian (fun y => b + A y) x 0 := by
  have he : fderiv ℝ (fun y => b + A y) = fun _ => A :=
    funext fun _ => (A.hasFDerivAt.const_add b).fderiv
  refine ⟨Eventually.of_forall (fun _ => (A.hasFDerivAt.const_add b).differentiableAt), ?_, ?_⟩
  · rw [he]
    exact differentiableAt_const _
  · intro i j
    rw [he, fderiv_const_apply]
    rfl

/-- Upper bound for every member of the same class by an affine majorant of the data. -/
theorem perron_member_le_affine (hn : 0 < n) (hl : 0 < l) (hF : in_family l L F)
    (hk : IsCompact (closure U)) (hu : u ∈ perronClass F U φ)
    (A : Point n →L[ℝ] ℝ) (b : ℝ) (h : ∀ x ∈ frontier U, φ x ≤ b + A x) :
    ∀ x ∈ closure U, u x ≤ b + A x :=
  ordinary_subsolution_le_smooth (v := fun y => b + A y) hn hl hF.1 hk hu.1 hu.2.1
    (continuous_const.add A.continuous).continuousOn (contDiff_const.add A.contDiff).contDiffOn
    (fun x _ => ⟨0, has_hessian_affine A b x, hF.2.le⟩)
    (fun x hx => (hu.2.2 x hx).trans (h x hx))

/-- Every affine minorant of the data gives a member. -/
theorem affine_mem_perronClass (hl : 0 ≤ l) (hF : in_family l L F)
    (hU : IsOpen U) (A : Point n →L[ℝ] ℝ) (b : ℝ)
    (h : ∀ x ∈ frontier U, b + A x ≤ φ x) :
    (fun y => b + A y) ∈ perronClass F U φ :=
  ⟨ordinary_subsolution_of_has_hessian hF.1 hl hU
      (fun x _ => ⟨0, has_hessian_affine A b x, hF.2.ge⟩),
    (continuous_const.add A.continuous).continuousOn, h⟩

/-- On the sphere, squared distance to the point of contact is affine in y. -/
theorem exists_sphere_barrier (hc : ContinuousOn φ (sphere 0 1))
    {z : Point n} (hz : z ∈ sphere 0 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (A : Point n →L[ℝ] ℝ) (b : ℝ), b + A z = ε ∧
      ∀ y ∈ sphere 0 1, |φ y - φ z| ≤ b + A y := by
  obtain ⟨δ, hδ, hloc⟩ := Metric.continuousWithinAt_iff.mp (hc z hz) ε hε
  obtain ⟨M, hM, hbd⟩ := ((isCompact_sphere (0 : Point n) 1).image_of_continuousOn
    (hc.sub (continuousOn_const (c := φ z)))).isBounded.exists_pos_norm_le
  let C := M / δ ^ 2
  have hC : 0 ≤ C := by unfold C; positivity
  let A : Point n →L[ℝ] ℝ := (-2 * C) • innerSL ℝ z
  have he (y : Point n) (hy : y ∈ sphere 0 1) :
      ε + 2*C + A y = ε + C * dist y z ^ 2 := by
    have hzn : ‖z‖ = 1 := by simpa using hz
    have hyn : ‖y‖ = 1 := by simpa using hy
    change ε + 2*C + (-2*C) * ⟪z, y⟫ = _
    rw [dist_comm, dist_eq_norm, norm_sub_sq_real, hzn, hyn]
    ring
  refine ⟨A, ε + 2*C, by simpa using he z hz, fun y hy => ?_⟩
  rw [he y hy]
  rcases lt_or_ge (dist y z) δ with hs | hs
  · have h := hloc hy hs
    rw [Real.dist_eq] at h
    exact h.le.trans (le_add_of_nonneg_right (mul_nonneg hC (sq_nonneg _)))
  · have h := hbd _ (mem_image_of_mem (fun y => φ y - φ z) hy)
    rw [Real.norm_eq_abs] at h
    have hMδ : M = C * δ ^ 2 := (div_mul_cancel₀ M (by positivity : δ ^ 2 ≠ 0)).symm
    exact h.trans (hMδ.le.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hδ.le hs 2) hC).trans (le_add_of_nonneg_left hε.le)))

end EndpointFN.Foundation
end
