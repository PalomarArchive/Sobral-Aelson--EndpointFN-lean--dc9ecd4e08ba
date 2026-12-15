module

public import EndpointFN.Frozen.Point
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An extremal direction of a homogeneous profile

A half-radius sphere stays strictly inside the punctured unit ball. The
homogeneity hypothesis extends its supporting power function to the whole
punctured ball. Differentiating the contact identifies the full derivative.
-/

public section
open Set Metric Filter
open scoped RealInnerProductSpace Topology ContDiff
namespace EndpointFN.Profile

variable {n : ℕ} {α : ℝ} {h : Point n → ℝ} {x : Point n}

theorem half_sphere_mem {y : Point n} (hy : ‖y‖ = 1 / 2) :
    y ∈ ball (0 : Point n) 1 \ {0} := by
  exact ⟨mem_ball_zero_iff.mpr (by rw [hy]; norm_num),
    (norm_pos_iff.mp (by rw [hy]; norm_num : 0 < ‖y‖))⟩

theorem half_direction {x : Point n} (hx : x ≠ 0) :
    ‖(2 * ‖x‖)⁻¹ • x‖ = 1 / 2 := by
  have hr := norm_pos_iff.mpr hx
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  field_simp

private theorem half_deriv {y : Point n} (hy : ‖y‖ = 1/2) :
    HasFDerivAt (fun z : Point n => ‖z‖) (innerSL ℝ ((2 : ℝ) • y)) y := by
  have hn : y ≠ 0 := (half_sphere_mem hy).2
  have hd := ((contDiffAt_norm (n := 1) ℝ hn).differentiableAt one_ne_zero).hasFDerivAt
  have hu := (hd.pow 2).unique (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  change HasFDerivAt (fun z : Point n => ‖z‖) _ y at hd
  change ((2 : ℕ) • ‖y‖ ^ (2 - 1 : ℕ)) • _ = _ at hu
  rw [show (2 : ℕ) • ‖y‖ ^ (2 - 1 : ℕ) = (1 : ℝ) by rw [hy]; norm_num,
    one_smul] at hu
  rw [map_smul]
  convert hd using 1
  simpa only [two_smul] using hu.symm

theorem exists_angular_maximum
    (hne : ∃ x ∈ ball (0 : Point n) 1 \ {0}, h x ≠ 0)
    (hh : ContDiffOn ℝ ∞ h (ball 0 1 \ {0}))
    (hhom : ∀ (t : ℝ) (x : Point n), 0 < t → x ∈ ball 0 1 \ {0} → t • x ∈ ball 0 1 \ {0} →
      h (t • x) = t ^ (1 + α) * h x) :
    ∃ (e : Point n) (σ : ℝ), ‖e‖ = 1 ∧ (σ = 1 ∨ σ = -1) ∧
      0 < σ * h ((1/2 : ℝ) • e) ∧
      ∀ z : Point n, σ * (1/2 * fderiv ℝ h ((1/2 : ℝ) • e) z) =
        (1 + α) * (σ * h ((1/2 : ℝ) • e)) * ⟪e,z⟫ := by
  obtain ⟨x,hx,hx0⟩ := hne
  have hx1 : 0 < ‖x‖ := norm_pos_iff.mpr hx.2
  have hsub : sphere (0 : Point n) (1/2) ⊆ ball 0 1 \ {0} :=
    fun _ hy => half_sphere_mem (mem_sphere_zero_iff_norm.mp hy)
  have hmem := mem_sphere_zero_iff_norm.mpr (half_direction (show x ≠ 0 from hx.2))
  obtain ⟨y,hy,hmax⟩ := (isCompact_sphere (0 : Point n) (1/2)).exists_isMaxOn
    ⟨_,hmem⟩ (hh.continuousOn.abs.mono hsub)
  have hy1 := mem_sphere_zero_iff_norm.mp hy
  have hy0 : 0 < |h y| := by
    apply lt_of_lt_of_le _ (hmax hmem)
    change 0 < |h _|
    rw [hhom _ _ (by positivity) hx (hsub hmem)]
    exact abs_pos.mpr (mul_ne_zero (Real.rpow_pos_of_pos (by positivity) _).ne' hx0)
  obtain ⟨σ,hs,he⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ σ * h y = |h y| := by
    rcases le_total 0 (h y) with h₀|h₀
    · exact ⟨1, Or.inl rfl, by rw [one_mul, abs_of_nonneg h₀]⟩
    · exact ⟨-1, Or.inr rfl, by rw [neg_one_mul, abs_of_nonpos h₀]⟩
  have hopen : IsOpen (ball (0 : Point n) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  let A := σ * h y
  have hm : IsLocalMax (fun z => σ * h z - (2 * ‖z‖) ^ (1 + α) * A) y := by
    filter_upwards [hopen.eventually_mem (hsub hy)] with z hz
    change σ * h z - (2 * ‖z‖) ^ (1 + α) * A ≤ σ * h y - (2 * ‖y‖) ^ (1 + α) * A
    rw [hy1, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.one_rpow, one_mul, show σ * h y - A = 0 from sub_self _]
    apply sub_nonpos.mpr
    have hr := norm_pos_iff.mpr (show z ≠ 0 from hz.2)
    let w := (2 * ‖z‖)⁻¹ • z
    have hw : w ∈ sphere (0 : Point n) (1/2) := mem_sphere_zero_iff_norm.mpr (half_direction hz.2)
    have hz' : (2 * ‖z‖) • w = z := smul_inv_smul₀ (by positivity) _
    have hh' := hhom (2 * ‖z‖) w (by positivity) (hsub hw) (by rw [hz']; exact hz)
    rw [hz'] at hh'
    rw [hh', mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_pos_of_pos (by positivity) _).le
    have hs' : σ * h w ≤ |h w| := by
      rcases hs with rfl | rfl
      · rw [one_mul]; exact le_abs_self _
      · rw [neg_one_mul]; exact neg_le_abs _
    exact hs'.trans ((hmax hw).trans_eq he.symm)
  have dh := (hh.contDiffAt (hopen.mem_nhds (hsub hy))).differentiableAt (by simp)
  have ht := hm.hasFDerivAt_eq_zero ((dh.hasFDerivAt.const_mul σ).sub
    ((((half_deriv hy1).const_mul 2).rpow_const (p := 1 + α)
      (Or.inl (by rw [hy1]; norm_num))).mul_const A))
  refine ⟨(2 : ℝ) • y,σ,?_,hs,?_,?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hy1]; norm_num
  · rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, he]; exact hy0
  intro z
  rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
  have ht' := DFunLike.congr_fun ht z
  simp only [sub_apply, smul_apply, smul_eq_mul,
    zero_apply, innerSL_apply_apply, hy1, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.one_rpow, A] at ht'
  linarith only [ht']

end EndpointFN.Profile
end
