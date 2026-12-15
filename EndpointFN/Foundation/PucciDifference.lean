module

public import EndpointFN.Foundation.PucciFamily
import Mathlib.Tactic.Linarith

/-! # Estimates for a difference of two positive semidefinite matrices

The two matrices may be any positive semidefinite summands of a difference.
In particular, radial barriers can be estimated without diagonalizing their Hessians.
-/

public section

namespace EndpointFN.Foundation

variable {n : ℕ} {l L : ℝ} {G : Sym n → ℝ} {P Q : Sym n}

/-- Apply the ellipticity bounds separately to both summands. -/
theorem in_family_sub_bounds (hG : in_family l L G)
    (hP : P.val.PosSemidef) (hQ : Q.val.PosSemidef) :
    l * P.val.trace - L * Q.val.trace ≤ G (P - Q) ∧
    G (P - Q) ≤ L * P.val.trace - l * Q.val.trace := by
  have ha := elliptic_add_bounds hG.1 0 hP
  have hb := elliptic_add_bounds hG.1 (P - Q) hQ
  rw [zero_add, hG.2, sub_zero] at ha
  rw [sub_add_cancel] at hb
  exact ⟨by linarith only [ha.1, hb.2], by linarith only [ha.2, hb.1]⟩

/-- A lower bound on the minimal Pucci operator for a difference of positive matrices. -/
theorem pucci_min_sub_lower (hl : 0 < l) (hlL : l ≤ L)
    (hP : P.val.PosSemidef) (hQ : Q.val.PosSemidef) :
    l * P.val.trace - L * Q.val.trace ≤ pucci l L (P - Q) :=
  (in_family_sub_bounds (in_family_pucci_min hl hlL) hP hQ).1

end EndpointFN.Foundation

end
