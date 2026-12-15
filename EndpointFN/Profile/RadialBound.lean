module

public import EndpointFN.Profile.RadialHessian
public import EndpointFN.Foundation.PucciBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Frobenius estimate for the Hessian perturbation

In unit directions the radial projections have magnitude at most one.
The tangential term costs an inverse radius, canceled by the extra power
in the growth bound for the undifferentiated profile.
-/

public section

open scoped RealInnerProductSpace Matrix.Norms.Frobenius

namespace EndpointFN.Profile

variable {n : ℕ} {x : Point n} {φ : ℝ → ℝ} {h : Point n → ℝ} {H K : Sym n}

private theorem radial_scalar_bound {r C α a b c d e u v w : ℝ}
    (hr : 0 < r) (hC : 0 < C) (ha : |a| ≤ C*r^α) (hb : |b| ≤ C*r^α)
    (hc : |c| ≤ C*r^(1+α)) (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hw : |w| ≤ 1) :
    |a*d*v + b*d*u + c*(e*u*v + d/r*(w-u*v))| ≤ 4*C*(r^α*|d| + r^(1+α)*|e|) := by
  have huv : |u*v| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hu hv (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hwv : |w-u*v| ≤ 2 := by
    linarith only [abs_sub w (u*v), hw, huv]
  have h₁ : |a*d*v| ≤ C*r^α*|d| := by
    rw [abs_mul, abs_mul]
    exact (mul_le_of_le_one_right (by positivity) hv).trans
      (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
  have h₂ : |b*d*u| ≤ C*r^α*|d| := by
    rw [abs_mul, abs_mul]
    exact (mul_le_of_le_one_right (by positivity) hu).trans
      (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
  have h₃ : |e*u*v| ≤ |e| := by
    rw [mul_assoc, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) huv
  have h₄ : |d/r*(w-u*v)| ≤ |d|/r*2 := by
    rw [abs_mul, abs_div, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left hwv (by positivity)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul c]
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂))
    (mul_le_mul hc ((abs_add_le _ _).trans (add_le_add h₃ h₄)) (abs_nonneg _) (by positivity))).trans ?_
  have he : C*r^(1+α)*(|d|/r*2) = 2*C*r^α*|d| := by
    rw [Real.rpow_add hr, Real.rpow_one]
    field_simp
  linarith only [he, show 0 ≤ C*r^(1+α)*|e| by positivity]

private theorem inner_abs_le_one {a b : Point n} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    |⟪a,b⟫| ≤ 1 := by simpa only [ha, hb, one_mul] using abs_real_inner_le_norm a b

theorem radial_product_entry_bound {C α : ℝ} (hx : x ≠ 0) (hφ : ContDiffAt ℝ 2 φ ‖x‖)
    (hH : has_hessian h x H) (hK : has_hessian (fun y => h y * φ ‖y‖) x K)
    (hC : 0 < C) (hh : |h x| ≤ C * ‖x‖^(1+α))
    (hd : ‖fderiv ℝ h x‖ ≤ C * ‖x‖^α) (i j : Fin n) :
    |(K - φ ‖x‖ • H).val i j| ≤
      4*C*(‖x‖^α*|deriv φ ‖x‖| + ‖x‖^(1+α)*|deriv (deriv φ) ‖x‖|) := by
  let a := EuclideanSpace.basisFun (Fin n) ℝ
  have hu : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hder (k) : |fderiv ℝ h x (a k)| ≤ C * ‖x‖^α := by
    rw [← Real.norm_eq_abs]
    simpa only [a.norm_eq_one k, mul_one] using
      (fderiv ℝ h x).le_of_opNorm_le hd (a k)
  have he (A : Sym n) : (a i).ofLp ⬝ᵥ A.val.mulVec (a j).ofLp = A.val i j := by
    simp only [a, EuclideanSpace.basisFun_apply]
    change Pi.single i (1 : ℝ) ⬝ᵥ A.val.mulVec (Pi.single j 1) = _
    rw [Matrix.mulVec_single_one, single_dotProduct, one_mul]
    rfl
  rw [← he, radial_product_bilinear hx hφ hH hK]
  exact radial_scalar_bound (norm_pos_iff.mpr hx) hC (hder i) (hder j) hh
    (inner_abs_le_one hu (a.norm_eq_one i)) (inner_abs_le_one hu (a.norm_eq_one j))
    (inner_abs_le_one (a.norm_eq_one i) (a.norm_eq_one j))

private theorem frobenius_of_entries (A : Sym n) {B : ℝ} (hB : 0 ≤ B)
    (he : ∀ i j, |A.val i j| ≤ B) : ‖A.val‖ ≤ (n : ℝ) * B := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hsum : (∑ i, ∑ j, ‖A.val i j‖ ^ (2 : ℝ)) ≤ ∑ _ : Fin n, ∑ _ : Fin n, B^2 := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [Real.rpow_two, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (he i j) 2
  refine hsum.trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Quantitative control of the entire Hessian remainder. -/
theorem radial_product_frobenius {C α : ℝ} (hx : x ≠ 0) (hφ : ContDiffAt ℝ 2 φ ‖x‖)
    (hH : has_hessian h x H) (hK : has_hessian (fun y => h y * φ ‖y‖) x K)
    (hC : 0 < C) (hh : |h x| ≤ C * ‖x‖^(1+α))
    (hd : ‖fderiv ℝ h x‖ ≤ C * ‖x‖^α) :
    ‖(K - φ ‖x‖ • H).val‖ ≤
      n * (4*C*(‖x‖^α*|deriv φ ‖x‖| + ‖x‖^(1+α)*|deriv (deriv φ) ‖x‖|)) :=
  frobenius_of_entries _ (by positivity) (radial_product_entry_bound hx hφ hH hK hC hh hd)

end EndpointFN.Profile

end
