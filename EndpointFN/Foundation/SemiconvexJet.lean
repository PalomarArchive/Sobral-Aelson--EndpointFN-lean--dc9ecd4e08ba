module

public import EndpointFN.Foundation.ConvexDerivative
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Semiconvex jets and comparison at an affine contact -/

public section

open Set Filter MeasureTheory PLaplacian
open scoped Topology RealInnerProductSpace

namespace EndpointFN.Foundation

variable {n : ℕ} {q : Point n → ℝ}

private theorem norm_sq_shift (x y : Point n) :
    ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x,y-x⟫ + ‖y-x‖ ^ 2 := by
  simpa only [add_sub_cancel] using norm_add_sq_real x (y-x)

/-- The same field works in every lower support inequality. -/
theorem semiconvex_lower_support (hq : ConvexOn ℝ univ q) (c : ℝ) (x y : Point n) :
    q x - c * ‖x‖^2 + ⟪subgradSel q x - (2*c) • x, y-x⟫ - c * ‖y-x‖^2 ≤
      q y - c * ‖y‖^2 := by
  rw [inner_sub_left, real_inner_smul_left, norm_sq_shift x y]
  linarith only [subgradSel_spec hq x y]

/-- The derivative of the support field gives the second-order term a.e. -/
theorem ae_semiconvex_jet (hq : ConvexOn ℝ univ q) (c : ℝ) :
    let f := fun y => q y - c * ‖y‖^2
    let P := fun y => subgradSel q y - (2*c) • y
    ∀ᵐ x ∂(volume : Measure (Point n)), ∃ A : Point n →L[ℝ] Point n,
      HasFDerivAt P A x ∧ (∀ v w, ⟪A v, w⟫ = ⟪A w, v⟫) ∧
      ∀ ε > 0, ∀ᶠ z in 𝓝 x, |f z - f x - ⟪P x,z-x⟫ -
        (1/2 : ℝ) * ⟪A (z-x),z-x⟫| ≤ ε * ‖z-x‖ ^ 2 := by
  intro f P
  filter_upwards [ae_subgrad_derivative hq] with x hx
  obtain ⟨B, hd, hB, h⟩ := hx
  refine ⟨_, hd.sub ((hasFDerivAt_id x).const_smul (2*c)), ?_, ?_⟩
  · intro v w
    change ⟪B v - (2*c) • v,w⟫ = ⟪B w - (2*c) • w,v⟫
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      hB v w, real_inner_comm v w]
  · intro ε hε
    filter_upwards [h ε hε] with z hz
    change |q z - c * ‖z‖^2 - (q x - c * ‖x‖^2) - ⟪subgradSel q x - (2*c) • x,z-x⟫ -
      (1/2 : ℝ) * ⟪B (z-x) - (2*c) • (z-x),z-x⟫| ≤ _
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, norm_sq_shift x z]
    convert hz using 2
    ring

/-- At a contact from above, compare the two Peano quadratic forms in every direction. -/
theorem peano_order_of_affine_contact {u w : Point n → ℝ} {x p q : Point n}
    {A B : Point n →L[ℝ] Point n}
    (hu : ∀ ε > 0, ∀ᶠ z in 𝓝 x, |u z - u x - ⟪p,z-x⟫ -
      (1/2 : ℝ) * ⟪A (z-x),z-x⟫| ≤ ε * ‖z-x‖^2)
    (hw : ∀ ε > 0, ∀ᶠ z in 𝓝 x, |w z - w x - ⟪q,z-x⟫ -
      (1/2 : ℝ) * ⟪B (z-x),z-x⟫| ≤ ε * ‖z-x‖^2)
    (hc : ∀ᶠ z in 𝓝 x, u z - w z ≤ u x - w x + ⟪p-q,z-x⟫) (v : Point n) :
    ⟪A v,v⟫ ≤ ⟪B v,v⟫ := by
  by_contra! hbad
  obtain ⟨ε, hε, hsmall⟩ := exists_pos_mul_lt (sub_pos.mpr hbad) (4 * ‖v‖^2)
  have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
    have hh : Continuous (fun t : ℝ => x + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa using (hh.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  obtain ⟨t, ht0, hu', hw', hc'⟩ :=
    ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and (ht.eventually ((hu ε hε).and ((hw ε hε).and hc)))).exists
  change 0 < t at ht0
  simp only [add_sub_cancel_left, map_smul, real_inner_smul_left, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, abs_of_pos ht0, inner_sub_left] at hu' hw' hc'
  have hh := mul_lt_mul_of_pos_left hsmall (sq_pos_of_pos ht0)
  linarith only [hh, (abs_le.mp hu').1, (abs_le.mp hw').2, hc']

end EndpointFN.Foundation
end
