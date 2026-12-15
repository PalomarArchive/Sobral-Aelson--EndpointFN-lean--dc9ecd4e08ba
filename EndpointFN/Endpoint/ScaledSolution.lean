module

public import EndpointFN.Frozen.LpSolution
import EndpointFN.Endpoint.ScaledTest
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring

/-! # Scaling an Lᵖ viscosity solution and subtracting an affine function

For each open test domain use its full inverse image in the original
coordinates. Test with the transported weak Hessian, divide the strict
margin by the squared radius, and carry both contact exclusions back.
-/

public section

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

namespace EndpointFN.Endpoint

variable {n : ℕ} {p r R : ℝ} {F : Sym n → ℝ} {u f : Point n → ℝ} {x : Point n}

/-- The affine normalization used for homogeneous replacement preserves
the original exponent p, including when the two radii coincide. -/
theorem lp_solution_scale (hr : 0 < r) (hrR : r ≤ R)
    (hu : lp_solution p F (ball x R) u f) (a : ℝ) (b : Point n) :
    let T := fun y : Point n => x + r • y
    let w := fun y => u (T y) - (a + ⟪b, T y⟫)
    let G := fun X : Sym n => r ^ 2 * F ((r ^ 2)⁻¹ • X)
    let g := fun y => r ^ 2 * f (T y)
    lp_solution p G (ball 0 1) w g := by
  intro T w G g
  let S := (testSimilarity x hr).symm
  have hST (y : Point n) : S (T y) = y := (testSimilarity x hr).symm_apply_apply y
  have hTS (z : Point n) : T (S z) = z := (testSimilarity x hr).apply_symm_apply z
  have hT : Continuous T := (testSimilarity x hr).continuous
  have hmap : MapsTo T (ball 0 1) (ball x R) := by
    intro y hy
    change dist (x + r • y) x < R
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact (mul_lt_of_lt_one_right hr (mem_ball_zero_iff.mp hy)).trans_le hrR
  refine ⟨hu.1, isOpen_ball, (hu.2.2.1.comp hT.continuousOn hmap).sub
    (continuous_const.add (continuous_const.inner hT)).continuousOn, ?_⟩
  intro V hV hVU v H hv ε hε
  let W := S ⁻¹' V
  let φ := fun z => v (S z) + (a + ⟪b,z⟫)
  let K := fun z => (r^2)⁻¹ • H (S z)
  have hW : IsOpen W := hV.preimage S.continuous
  have hWU : W ⊆ ball x R := by
    intro z hz
    have hm : T (S z) ∈ ball x R := hmap (hVU hz)
    rwa [hTS] at hm
  have hφ : sobolev_test p W φ K := sobolev_test_scale_add_affine x hr hv a b
  have hq : 0 < r^2 := sq_pos_of_pos hr
  obtain ⟨hmax, hmin⟩ := hu.2.2.2 W hW hWU φ K hφ (ε / r^2) (div_pos hε hq)
  have hmem (y) (hy : y ∈ V) : T y ∈ W := by
    change S (T y) ∈ V
    rwa [hST]
  have heq : u - φ = (w - v) ∘ S := by
    funext z
    simp only [Pi.sub_apply, φ, Function.comp_apply, w, hTS]
    ring
  constructor
  · intro hle y hy hm
    apply hmax _ (T y) (hmem y hy)
    · rw [heq]
      have hc : IsLocalMax (w - v) (S (T y)) := by
        rw [hST]
        exact hm.isLocalMax (hV.mem_nhds hy)
      exact (hc.comp_continuous S.continuous.continuousAt).isLocalMaxOn W
    filter_upwards [testSimilarity_ae x hr hle] with z hz
    change r^2 * F (K z) ≤ r^2 * f (T (S z)) - ε at hz
    rw [hTS] at hz
    rwa [← mul_le_mul_iff_right₀ hq, mul_sub, mul_div_cancel₀ _ hq.ne']
  · intro hge y hy hm
    apply hmin _ (T y) (hmem y hy)
    · rw [heq]
      have hc : IsLocalMin (w - v) (S (T y)) := by
        rw [hST]
        exact hm.isLocalMin (hV.mem_nhds hy)
      exact (hc.comp_continuous S.continuous.continuousAt).isLocalMinOn W
    filter_upwards [testSimilarity_ae x hr hge] with z hz
    change r^2 * f (T (S z)) + ε ≤ r^2 * F (K z) at hz
    rw [hTS] at hz
    rwa [← mul_le_mul_iff_right₀ hq, mul_add, mul_div_cancel₀ _ hq.ne']

end EndpointFN.Endpoint

end
