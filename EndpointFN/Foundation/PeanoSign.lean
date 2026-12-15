module

public import EndpointFN.Foundation.PerronBasic
public import EndpointFN.Foundation.SymmetricJet
import EndpointFN.Foundation.PerronTest
import Mathlib.Tactic.Linarith

/-! # Operator sign at an upper Peano contact

A strictly negative operator value would persist for a small positive quadratic
perturbation. The one-sided remainder then makes the perturbed polynomial an
ordinary upper test, contradicting the subsolution sign.
-/

public section

open Filter
open scoped RealInnerProductSpace Topology

namespace EndpointFN.Foundation

variable {n : ℕ} {F : Sym n → ℝ} {U : Set (Point n)} {u : Point n → ℝ}
  {x : Point n} {A : Point n →L[ℝ] Point n}

/-- The ordinary subsolution inequality extends to second-order upper expansions
with a Peano remainder. No differentiability of the subsolution is required. -/
theorem peano_subsolution_sign (hF : Continuous F) (hu : ordinary_subsolution F U u)
    (hx : x ∈ U) (p : Point n) (hA : ∀ v w, ⟪A v, w⟫ = ⟪A w, v⟫)
    (hr : ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝 x,
      u y - u x - ⟪p, y - x⟫ - (1 / 2 : ℝ) * ⟪A (y - x), y - x⟫ ≤ ε * ‖y - x‖ ^ 2) :
    0 ≤ F (matrixOfSymmetric A hA) := by
  by_contra! hneg
  have hsign : 0 < (-1 : ℝ) * F (matrixOfSymmetric A hA) := by
    simpa only [neg_one_mul, neg_pos] using hneg
  obtain ⟨ε, hε, w, hw, hwloc⟩ := exists_strict_test_perturbation hF
    (contDiff_symmetric_quadratic A (u x) p x).contDiffAt
    (has_hessian_symmetric_quadratic hA (u x) p x x) hsign
  obtain ⟨hc, H, hH, hbad⟩ := hwloc.self_of_nhds
  have he : w x = u x := by
    rw [hw]
    simp only [sub_self, inner_zero_right, mul_zero, add_zero, dist_self, pow_two, sub_zero]
  have hm : IsLocalMax (u - w) x := by
    filter_upwards [hr ε hε] with y hy
    change u y - w y ≤ u x - w x
    rw [he, hw, dist_eq_norm]
    linarith only [hy]
  have hgood := hu.2.2 x hx w hc H hH (hm.isLocalMaxOn U)
  exact hgood.not_gt (by simpa only [neg_one_mul, neg_pos] using hbad)

end EndpointFN.Foundation

end
