module

public import EndpointFN.Foundation.Alexandrov
public import EndpointFN.Frozen.Point
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Almost everywhere derivative of a selected subgradient

The proximal map is the gradient of a differentiable convex potential.
Its derivative is symmetric wherever it exists. Differentiating the
subgradient selection at the good points uses the quantitative linear
approximation from Moosavi's proof of Alexandrov's theorem.
-/

public section

open Set Filter MeasureTheory PLaplacian
open scoped RealInnerProductSpace Topology

namespace EndpointFN.Foundation

variable {n : ℕ} {f : Point n → ℝ}

/-- The supporting-plane inequalities for a Lipschitz field give a first derivative. -/
theorem hasFDerivAt_of_lipschitz_support {P : Point n → Point n}
    (hp : LipschitzWith 1 P) (hs : ∀ x y, f x + ⟪P x, y - x⟫ ≤ f y) (x : Point n) :
    HasFDerivAt f (innerSL ℝ (P x)) x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds x hε] with y hy
  have hle : ‖P y - P x‖ ≤ ‖y - x‖ := by
    simpa [dist_eq_norm] using hp.dist_le_mul y x
  change ‖f y - f x - ⟪P x, y - x⟫‖ ≤ ε * ‖y - x‖
  have hu : f y - f x - ⟪P x, y - x⟫ ≤ ⟪P y - P x, y - x⟫ := by
    rw [inner_sub_left]
    have h := hs y x
    rw [← neg_sub y x, inner_neg_right] at h
    linarith only [h]
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f y - f x - ⟪P x, y - x⟫ by
    linarith only [hs x y])]
  rw [Metric.mem_ball, dist_eq_norm] at hy
  exact hu.trans ((real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hle.trans hy.le) (norm_nonneg _)))

/-- Symmetry of the proximal derivative does not require the convex function to be smooth. -/
theorem prox_derivative_symmetric (hf : ConvexOn ℝ univ f) {x : Point n}
    {B : Point n →L[ℝ] Point n} (hB : HasFDerivAt (proxMap f) B x) :
    ∀ v w, ⟪B v, w⟫ = ⟪B w, v⟫ := by
  let P := proxMap f
  let g := fun y => ⟪P y, y⟫ - (1/2 : ℝ) * ‖P y‖ ^ 2 - f (P y)
  have hs (y z : Point n) : g y + ⟪P y, z-y⟫ ≤ g z := by
    have h : f (P z) + 1/2 * ‖P z - z‖^2 ≤ f (P y) + 1/2 * ‖P y - z‖^2 :=
      prox_min hf z (P y)
    rw [norm_sub_sq_real, norm_sub_sq_real] at h
    unfold g
    rw [inner_sub_right]
    linarith only [h]
  have hd := hasFDerivAt_of_lipschitz_support (prox_lipschitz hf) hs
  exact second_derivative_symmetric hd ((innerSL ℝ).hasFDerivAt.comp x hB)

/-- The selected subgradient has a symmetric derivative and gives the Peano expansion
with that same derivative. -/
theorem ae_subgrad_derivative (hf : ConvexOn ℝ univ f) :
    ∀ᵐ x ∂(volume : Measure (Point n)), ∃ A : Point n →L[ℝ] Point n,
      HasFDerivAt (subgradSel f) A x ∧
      (∀ v w, ⟪A v, w⟫ = ⟪A w, v⟫) ∧
      ∀ ε > 0, ∀ᶠ z in 𝓝 x, |f z - f x - ⟪subgradSel f x, z-x⟫ -
        (1/2 : ℝ) * ⟪A (z-x), z-x⟫| ≤ ε * ‖z-x‖ ^ 2 := by
  filter_upwards [ae_good hf] with x hx
  obtain ⟨y, hxy, hd, hdet, hp⟩ := hx
  let B := fderiv ℝ (proxMap f) y
  have hB : HasFDerivAt (proxMap f) B y := hd.hasFDerivAt
  obtain ⟨C, hCB, hBC⟩ := exists_inv_of_det hdet
  let A := C - ContinuousLinearMap.id ℝ (Point n)
  have happrox : ∀ ε > 0, ∃ δ > 0, ∀ z, ‖z - x‖ < δ →
      ‖subgradSel f z - (y - x) - A (z - x)‖ ≤ ε * ‖z - x‖ := by
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := subgrad_linear_approx hf hxy hB hCB hp hε
    exact ⟨δ, hδ, fun z hz => h z _ hz (subgradSel_spec hf z)⟩
  have he : subgradSel f x = y - x := by
    obtain ⟨δ, hδ, h⟩ := happrox 1 one_pos
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    exact le_antisymm (by simpa using h x (by simpa using hδ)) (norm_nonneg _)
  refine ⟨A, ?_, ?_, ?_⟩
  · rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := happrox ε hε
    filter_upwards [Metric.ball_mem_nhds x hδ] with z hz
    rw [he]
    exact h z (by rwa [Metric.mem_ball, dist_eq_norm] at hz)
  · intro v w
    have hh := prox_derivative_symmetric hf hB (C v) (C w)
    change ⟪fderiv ℝ (proxMap f) y (C v), C w⟫ = ⟪fderiv ℝ (proxMap f) y (C w), C v⟫ at hh
    rw [hBC, hBC, real_inner_comm (C w) v, real_inner_comm (C v) w] at hh
    change ⟪C v - v, w⟫ = ⟪C w - w, v⟫
    rw [inner_sub_left, inner_sub_left, hh, real_inner_comm v w]
  · intro ε hε
    obtain ⟨δ, hδ, h⟩ := peano_of_approx (subgradSel_spec hf) happrox hε
    filter_upwards [Metric.ball_mem_nhds x hδ] with z hz
    rw [he]
    simpa only [add_sub_cancel] using h (z-x) (by rwa [Metric.mem_ball, dist_eq_norm] at hz)

end EndpointFN.Foundation
end
