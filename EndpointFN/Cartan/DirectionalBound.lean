module

public import EndpointFN.Frozen.Point
public import EndpointFN.Frozen.Pucci
import EndpointFN.Foundation.PucciSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A single direction in the upper Pucci bound

In the eigenbasis, each squared projection of a unit vector lies in [0,1].
Its quadratic form is therefore at most the sum of positive eigenvalues.
The ellipticity gap can be assigned to any one such direction.
-/

public section

open EndpointFN EndpointFN.Foundation
open scoped RealInnerProductSpace

namespace EndpointFN.Cartan

variable {n : ℕ} {z : Point n} {L : ℝ}

/-- The quadratic form of a unit vector is bounded by the positive spectral sum. -/
private theorem directional_le_positive_sum (X : Sym n) (hz : ‖z‖ = 1) :
    z.ofLp ⬝ᵥ X.val.mulVec z.ofLp ≤
      ∑ i, max ((show X.val.IsHermitian from X.property).eigenvalues i) 0 := by
  have hX : X.val.IsHermitian := X.property
  have he : z.ofLp ⬝ᵥ X.val.mulVec z.ofLp = ⟪X.val.toEuclideanLin z, z⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, WithLp.ofLp_toLp]
  rw [he, inner_toEuclideanLin_eq_sum hX]
  apply Finset.sum_le_sum
  intro i _
  have habs := norm_inner_le_norm (𝕜 := ℝ) (hX.eigenvectorBasis i) z
  rw [Real.norm_eq_abs, hX.eigenvectorBasis.norm_eq_one, hz, one_mul] at habs
  have hsq : ⟪hX.eigenvectorBasis i, z⟫ ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) habs
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _)).trans
    (mul_le_of_le_one_left (le_max_right _ _) hsq)

/-- Pucci lower bound by the trace plus an arbitrary nonnegative weight
on one unit direction. -/
theorem trace_add_direction_le_pucci (X : Sym n) (hz : ‖z‖ = 1) (hL : 1 ≤ L) :
    X.val.trace + (L - 1) * (z.ofLp ⬝ᵥ X.val.mulVec z.ofLp) ≤ pucci L 1 X := by
  have h := mul_le_mul_of_nonneg_left (directional_le_positive_sum X hz) (sub_nonneg.mpr hL)
  refine (add_le_add_right h X.val.trace).trans_eq ?_
  have htr := pucci_same 1 X
  rw [one_mul] at htr
  rw [← htr]
  unfold pucci
  dsimp only
  ring

end EndpointFN.Cartan

end
