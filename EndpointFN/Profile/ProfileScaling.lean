module

public import EndpointFN.Frozen.Point
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! # Homogeneous profiles on the punctured ball

Differentiate the homogeneity identity on neighborhoods where both points
are in the domain. Uniform estimates use the compact sphere of radius one
half, avoiding any assumption at the boundary of the unit ball.
-/

public section

open Set Metric Filter
open scoped ContDiff Topology

namespace EndpointFN.Profile

variable {n : ℕ} {α : ℝ} {h : Point n → ℝ} {x : Point n}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem homogeneous_fderiv {V : Set (Point n)} (hV : IsOpen V)
    {f : Point n → E} {β : ℝ} (hf : DifferentiableOn ℝ f V)
    (hhom : ∀ (t : ℝ) (x : Point n), 0 < t → x ∈ V → t • x ∈ V →
      f (t • x) = t ^ β • f x)
    {t : ℝ} (ht : 0 < t) (hx : x ∈ V) (htx : t • x ∈ V) :
    fderiv ℝ f (t • x) = t ^ (β-1) • fderiv ℝ f x := by
  have hc : Continuous (fun y : Point n => t • y) := continuous_id.const_smul t
  have he : (fun y => f (t • y)) =ᶠ[𝓝 x] (fun y => t ^ β • f y) := by
    filter_upwards [hV.mem_nhds hx, hc.continuousAt (hV.mem_nhds htx)] with y hy hty
    exact hhom t y ht hy hty
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_smul, fderiv_fun_const_smul ((hf x hx).differentiableAt (hV.mem_nhds hx))] at hd
  rw [Real.rpow_sub_one ht.ne', div_eq_inv_mul, ← smul_smul, ← hd, inv_smul_smul₀ ht.ne']

private theorem homogeneous_bound {f : Point n → E} {β : ℝ}
    (hf : ContinuousOn f (ball 0 1 \ {0}))
    (hhom : ∀ (t : ℝ) (x : Point n), 0 < t → x ∈ ball 0 1 \ {0} →
      t • x ∈ ball 0 1 \ {0} → f (t • x) = t ^ β • f x) :
    ∃ C : ℝ, ∀ x ∈ ball (0 : Point n) 1 \ {0}, ‖f x‖ ≤ C * ‖x‖ ^ β := by
  have hsub : sphere (0 : Point n) (1/2) ⊆ ball 0 1 \ {0} := by
    intro y hy
    have he := mem_sphere_zero_iff_norm.mp hy
    exact ⟨mem_ball_zero_iff.mpr (by linarith only [he]),
      norm_pos_iff.mp (by linarith only [he])⟩
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : Point n) (1/2)).exists_bound_of_continuousOn
    (hf.mono hsub)
  refine ⟨(2 : ℝ)^β * C, ?_⟩
  intro y hy
  have hy₀ : 0 < ‖y‖ := norm_pos_iff.mpr hy.2
  let t := 2*‖y‖
  have ht : 0 < t := by unfold t; positivity
  let z := t⁻¹ • y
  have hz : z ∈ sphere (0 : Point n) (1/2) := by
    rw [mem_sphere_zero_iff_norm, show z = t⁻¹ • y from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ht)]
    unfold t
    field_simp
  have he : t • z = y := smul_inv_smul₀ ht.ne' y
  have h := hhom t z ht (hsub hz) (by rwa [he])
  rw [he] at h
  rw [h, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht _)]
  refine (mul_le_mul_of_nonneg_left (hC z hz) (Real.rpow_pos_of_pos ht β).le).trans_eq ?_
  unfold t
  rw [Real.mul_rpow (by norm_num) hy₀.le]
  ring

/-- The derivative has degree α at all pairs of admissible dilates. -/
theorem profile_fderiv_smul (hh : ContDiffOn ℝ ∞ h (ball 0 1 \ {0}))
    (hhom : ∀ (t : ℝ) (x : Point n), 0 < t → x ∈ ball 0 1 \ {0} →
      t • x ∈ ball 0 1 \ {0} → h (t • x) = t ^ (1 + α) * h x)
    {t : ℝ} (ht : 0 < t) (hx : x ∈ ball 0 1 \ {0}) (htx : t • x ∈ ball 0 1 \ {0}) :
    fderiv ℝ h (t • x) = t ^ α • fderiv ℝ h x := by
  simpa only [add_sub_cancel_left] using homogeneous_fderiv (β := 1 + α)
    (isOpen_ball.sdiff isClosed_singleton) (hh.differentiableOn (by simp)) hhom ht hx htx

/-- One constant bounds the profile and both derivatives on the entire punctured ball. -/
theorem profile_scaling (hh : ContDiffOn ℝ ∞ h (ball 0 1 \ {0}))
    (hhom : ∀ (t : ℝ) (x : Point n), 0 < t → x ∈ ball 0 1 \ {0} →
      t • x ∈ ball 0 1 \ {0} → h (t • x) = t ^ (1 + α) * h x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ ball (0 : Point n) 1 \ {0}, |h x| ≤ C * ‖x‖^(1+α) ∧
      ‖fderiv ℝ h x‖ ≤ C * ‖x‖^α ∧ ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ C * ‖x‖^(α-1) := by
  let V := ball (0 : Point n) 1 \ {0}
  have hV : IsOpen V := isOpen_ball.sdiff isClosed_singleton
  have hd : ContDiffOn ℝ 1 (fderiv ℝ h) V := hh.fderiv_of_isOpen hV (by simp)
  have he : ∀ (t : ℝ) (x : Point n), 0 < t → x ∈ V → t • x ∈ V →
      fderiv ℝ h (t • x) = t ^ α • fderiv ℝ h x :=
    fun _ _ => profile_fderiv_smul hh hhom
  obtain ⟨A, ha⟩ := homogeneous_bound (β := 1+α) hh.continuousOn hhom
  obtain ⟨B, hb⟩ := homogeneous_bound hd.continuousOn he
  obtain ⟨D, hd₂⟩ := homogeneous_bound (β := α-1)
    (hd.continuousOn_fderiv_of_isOpen hV le_rfl)
    (fun _ _ => homogeneous_fderiv hV hd.differentiableOn_one he)
  let C := max 1 (max A (max B D))
  have h₁ : 1 ≤ C := le_max_left _ _
  have h₂ : A ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : max B D ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, zero_lt_one.trans_le h₁, fun y hy => ?_⟩
  rw [← Real.norm_eq_abs]
  exact ⟨(ha y hy).trans (mul_le_mul_of_nonneg_right h₂ (by positivity)),
    (hb y hy).trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans h₃) (by positivity)),
    (hd₂ y hy).trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans h₃) (by positivity))⟩

end EndpointFN.Profile

end
