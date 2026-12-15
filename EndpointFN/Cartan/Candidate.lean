module

public import EndpointFN.Cartan.Cubic
public import EndpointFN.Cartan.MeanBound
public import EndpointFN.Frozen.HasHessian
import EndpointFN.Foundation.Hessian
import EndpointFN.Foundation.ClassicalContact
import EndpointFN.Profile.RadialHessian
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The homogeneous cubic divided by the three-halves power of the radius -/

@[expose] public section
noncomputable section
open Set Metric EndpointFN
open scoped RealInnerProductSpace ContDiff
namespace EndpointFN.Cartan

variable {n : ℕ} (E : Point n →L[ℝ] Mat) {x : Point n}

def candidate (x : Point n) : ℝ := cubic E x * ‖x‖ ^ (-3/2 : ℝ)

theorem candidate_smooth (hx : x ≠ 0) : ContDiffAt ℝ ∞ (candidate E) x :=
  (contDiff_cubic E).contDiffAt.mul
    ((contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx))

theorem candidate_smul {t : ℝ} (ht : 0 < t) (x : Point n) :
    candidate E (t • x) = t ^ (1 + 1/2 : ℝ) * candidate E x := by
  unfold candidate
  rw [cubic_smul,norm_smul,Real.norm_eq_abs,abs_of_pos ht,
    Real.mul_rpow ht.le (norm_nonneg _), show (1 + 1/2 : ℝ) = (3 : ℕ) + (-3/2 : ℝ) by norm_num,
    Real.rpow_add ht, Real.rpow_natCast]
  ring

theorem candidate_nonzero (hsurj : ∀ M : Mat, M.IsHermitian → M.trace = 0 → ∃ x, E x = M) :
    ∃ x ∈ ball (0 : Point n) 1 \ {0}, candidate E x ≠ 0 := by
  obtain ⟨x,hx⟩ := exists_cubic_ne_zero E hsurj
  have hx0 : x ≠ 0 := by rintro rfl; simp [cubic] at hx
  have hnx := norm_pos_iff.mpr hx0
  let t := (2 * ‖x‖)⁻¹
  have ht : 0 < t := by unfold t; positivity
  refine ⟨t • x,⟨mem_ball_zero_iff.mpr ?_, smul_ne_zero ht.ne' hx0⟩,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    unfold t
    rw [inv_mul_lt_iff₀ (by positivity)]
    linarith
  rw [candidate_smul E ht,candidate]
  exact mul_ne_zero (Real.rpow_pos_of_pos ht _).ne'
    (mul_ne_zero hx (Real.rpow_pos_of_pos hnx _).ne')

theorem candidate_hessian_scale {H : Point n → Sym n}
    (hH : ∀ y ≠ 0, has_hessian (candidate E) y (H y))
    (t : ℝ) (x : Point n) (ht : 0 < t) (hx : x ≠ 0) :
    H (t • x) = t ^ ((1/2 : ℝ) - 1) • H x := by
  have hg (z : Point n) (hz : z ≠ 0) :
      fderiv ℝ (candidate E) (t • z) = t ^ (1/2 : ℝ) • fderiv ℝ (candidate E) z := by
    have h := deriv_under_scaling (f := candidate E) ht
      ((candidate_smooth E hz).differentiableAt (by simp))
      (c := t ^ (1 + 1/2 : ℝ)) (candidate_smul E ht)
    rwa [← Real.rpow_sub_one ht.ne', add_sub_cancel_left] at h
  have hf : (fun z => fderiv ℝ (candidate E) (t • z)) =ᶠ[nhds x]
      (fun z => t ^ (1/2 : ℝ) • fderiv ℝ (candidate E) z) := by
    filter_upwards [eventually_ne_nhds hx] with z hz using hg z hz
  have h₀ := hH x hx
  have hs := hf.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_smul, fderiv_fun_const_smul h₀.2.1] at hs
  have h₂ : fderiv ℝ (fderiv ℝ (candidate E)) (t • x) =
      t ^ ((1/2 : ℝ)-1) • fderiv ℝ (fderiv ℝ (candidate E)) x := by
    rw [Real.rpow_sub_one ht.ne',div_eq_inv_mul,← smul_smul,← hs,inv_smul_smul₀ ht.ne']
  apply Subtype.ext
  refine Matrix.ext fun i j => ?_
  change _ = t ^ ((1/2 : ℝ) - 1) • (H x).val i j
  rw [(hH _ (smul_ne_zero ht.ne' hx)).2.2, h₀.2.2,h₂,smul_apply,smul_apply]

theorem candidate_directional {x z : Point n} (hx : ‖x‖ = 1) (hz : ‖z‖ = 1)
    (ho : ⟪x,z⟫ = 0) {K : Sym n} (hK : has_hessian (candidate E) x K) :
    z.ofLp ⬝ᵥ K.val.mulVec z.ofLp =
      2 * (E x * E z * E z).trace.re - (3/2) * cubic E x := by
  have hx0 : x ≠ 0 := norm_pos_iff.mp (by rw [hx]; norm_num)
  obtain ⟨H,hH⟩ := Foundation.exists_has_hessian
    (((contDiff_cubic E).contDiffAt (x := x)).of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞))
  let φ := fun r : ℝ => r ^ (-3/2 : ℝ)
  have hφ : ContDiffAt ℝ 2 φ ‖x‖ :=
    Real.contDiffAt_rpow_const_of_ne (norm_ne_zero_iff.mpr hx0)
  have hd : deriv φ 1 = -3/2 := by
    simpa only [φ,Real.one_rpow,mul_one] using
      (Real.hasDerivAt_rpow_const (x := 1) (p := (-3/2 : ℝ)) (Or.inl one_ne_zero)).deriv
  have hq := Profile.radial_product_quadratic hx0 hφ hH hK z
  dsimp only at hq
  rw [hx,hz,inv_one,one_smul,ho, show φ 1 = 1 from Real.one_rpow _,one_smul,hd] at hq
  change z.ofLp ⬝ᵥ (K.val - H.val).mulVec z.ofLp = _ at hq
  rw [Matrix.sub_mulVec,dotProduct_sub, ← Foundation.snd_fderiv_eq_dotProduct_mulVec hH,
    fderiv_fderiv_cubic] at hq
  linarith only [hq]

end EndpointFN.Cartan
end
end
