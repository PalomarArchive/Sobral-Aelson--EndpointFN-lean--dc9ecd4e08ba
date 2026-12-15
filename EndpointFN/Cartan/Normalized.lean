module

public import EndpointFN.Cartan.Cubic
public import EndpointFN.Cartan.MeanBound
import EndpointFN.Profile.RadialDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Controlling the difference of normalized cubic values by one derivative -/

@[expose] public section
noncomputable section
open EndpointFN
open scoped RealInnerProductSpace ContDiff
namespace EndpointFN.Cartan

variable {n : ℕ} (E : Point n →L[ℝ] Mat)

def normalized (x : Point n) : ℝ := cubic E x * ‖x‖ ^ (-2 : ℝ)

theorem normalized_smul (t : ℝ) (x : Point n) :
    normalized E (t • x) = t * normalized E x := by
  unfold normalized
  rw [cubic_smul,norm_smul, Real.norm_eq_abs, Real.rpow_neg (by positivity),
    Real.rpow_neg (by positivity), Real.rpow_two, Real.rpow_two, mul_pow, sq_abs, mul_inv]
  by_cases h : t = 0
  · simp [h]
  field_simp

theorem normalized_differentiable (x : Point n) (hx : x ≠ 0) :
    DifferentiableAt ℝ (normalized E) x := by
  apply ((contDiff_cubic E).differentiable (by simp) x).mul
  exact (differentiableAt_id.norm ℝ hx).rpow_const (Or.inl (norm_ne_zero_iff.mpr hx))

theorem normalized_deriv {x : Point n} (hx : ‖x‖ = 1) (z : Point n) :
    fderiv ℝ (normalized E) x z =
    (E x * E x * E z).trace.re - (2/3) * (E x * E x * E x).trace.re * ⟪x,z⟫ := by
  let φ := fun r : ℝ => r ^ (-2 : ℝ)
  have hx0 : x ≠ 0 := norm_pos_iff.mp (by rw [hx]; norm_num)
  have hd : HasDerivAt φ (-2) ‖x‖ := by
    simpa [φ,hx] using Real.hasDerivAt_rpow_const (x := ‖x‖) (p := (-2 : ℝ))
      (Or.inl (norm_ne_zero_iff.mpr hx0))
  have ht := ((contDiff_cubic E).differentiable (by simp) x).hasFDerivAt.mul
    (hd.differentiableAt.comp x (differentiableAt_id.norm ℝ hx0)).hasFDerivAt
  change fderiv ℝ ((cubic E) * (φ ∘ norm)) x z = _
  rw [ht.fderiv, add_apply, smul_apply, smul_apply, fderiv_cubic]
  have hr := Profile.radial_fderiv_apply hx0 hd.differentiableAt z
  rw [hd.deriv, hx, inv_one, one_smul] at hr
  change cubic E x * fderiv ℝ (fun y => φ ‖y‖) x z + φ ‖x‖ * _ = _
  rw [hr,hx, show φ 1 = 1 from Real.one_rpow _, cubic]
  ring

theorem normalized_difference
    (hE : ∀ x, (E x).IsHermitian ∧ (E x).trace = 0)
    (hip : ∀ x y, (E x * E y).trace.re = ⟪x,y⟫)
    {u v : Point n} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (a b d : ℝ) (hd : 0 ≤ d)
    (hbound : ∀ U : Mat, U.IsHermitian → U.trace = 0 → (U*U).trace.re = 1 →
      (U*U*E (a • u - b • v)).trace.re -
        (2/3) * (U*U*U).trace.re * (U*E (a • u - b • v)).trace.re ≤ d/2) :
    a * cubic E u - b * cubic E v ≤ d / 2 := by
  have h₀ (w : Point n) (hw : ‖w‖ = 1) :
      fderiv ℝ (normalized E) w (a • u - b • v) ≤ d / 2 := by
    have h := hbound (E w) (hE _).1 (hE _).2 (by
      rw [hip, real_inner_self_eq_norm_sq,hw,one_pow])
    rwa [normalized_deriv E hw, ← hip]
  have h := directional_mean (by positivity : 0 ≤ d / 2) (normalized_differentiable E)
    (normalized_smul E) h₀
  rw [normalized_smul, normalized_smul] at h
  simpa only [normalized,hu,hv,Real.one_rpow,mul_one] using h

end EndpointFN.Cartan
end
end
