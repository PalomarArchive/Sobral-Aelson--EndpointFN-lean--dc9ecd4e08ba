module

public import EndpointFN.Foundation.PucciSupport
public import EndpointFN.Frozen.HasHessian
import EndpointFN.Foundation.ClassicalContact
import Mathlib.Tactic.Linarith

/-! # Trace control in the strict Pucci cone

If the minimal Pucci sum is nonnegative then the trace is nonnegative. A strict
gap between ellipticity constants also controls the sum of the absolute eigenvalues
and hence every directional second derivative.
-/

public section

open scoped RealInnerProductSpace

namespace EndpointFN.Foundation

variable {n : ℕ} {l L : ℝ} {X : Sym n}

theorem trace_nonneg_of_pucci_min (hl : 0 < l) (hlL : l ≤ L) (h : 0 ≤ pucci l L X) :
    0 ≤ X.val.trace := by
  have hp := h.trans (pucci_mono_weights le_rfl hlL X)
  rw [pucci_same] at hp
  exact (mul_nonneg_iff_of_pos_left hl).mp hp

theorem sum_abs_eigenvalues_le_trace (hlL : l < L) (h : 0 ≤ pucci l L X) :
    (∑ i, |(show X.val.IsHermitian from X.property).eigenvalues i|) ≤
      ((L+l) / (L-l)) * X.val.trace := by
  have hX : X.val.IsHermitian := X.property
  let e := hX.eigenvalues
  have htr : X.val.trace = (∑ i, max (e i) 0) + ∑ i, min (e i) 0 := by
    rw [← Finset.sum_add_distrib, hX.trace_eq_sum_eigenvalues]
    simp only [max_add_min, add_zero, RCLike.ofReal_real_eq_id, id_eq, e]
  have hab : (∑ i, |e i|) = (∑ i, max (e i) 0) - ∑ i, min (e i) 0 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases le_total 0 (e i) with hi | hi
    · rw [abs_of_nonneg hi, max_eq_left hi, min_eq_right hi, sub_zero]
    · rw [abs_of_nonpos hi, max_eq_right hi, min_eq_left hi, zero_sub]
  change 0 ≤ l * (∑ i, max (e i) 0) + L * ∑ i, min (e i) 0 at h
  change (∑ i, |e i|) ≤ _
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hlL), hab, htr]
  linarith only [h]

/-- Directional estimate with the explicit ellipticity factor. -/
theorem abs_snd_fderiv_le_trace {u : Point n → ℝ} {x : Point n} (hlL : l < L)
    (hX : has_hessian u x X) (h : 0 ≤ pucci l L X) (v : Point n) :
    |fderiv ℝ (fderiv ℝ u) x v v| ≤ ‖v‖ ^ 2 * (((L+l)/(L-l)) * X.val.trace) := by
  have hM : X.val.IsHermitian := X.property
  have he : fderiv ℝ (fderiv ℝ u) x v v = ⟪X.val.toEuclideanLin v, v⟫ := by
    rw [snd_fderiv_eq_dotProduct_mulVec hX, EuclideanSpace.inner_eq_star_dotProduct,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, star_trivial]
  rw [he, inner_toEuclideanLin_eq_sum hM]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (sum_abs_eigenvalues_le_trace hlL h) (sq_nonneg _)))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hi := abs_real_inner_le_norm (hM.eigenvectorBasis i) v
  rw [OrthonormalBasis.norm_eq_one, one_mul] at hi
  rw [abs_mul, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hi 2) (abs_nonneg _)

end EndpointFN.Foundation

end
