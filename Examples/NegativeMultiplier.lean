module

public import EndpointFN.Frozen.SingularProfileTest
import Examples.Perturbation
import EndpointFN.Foundation.PucciSimilarity
import EndpointFN.Foundation.RhsComparison
import EndpointFN.Foundation.PerronTest
import EndpointFN.Foundation.Hessian
import EndpointFN.Profile.Definite
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith

/-! # A constant negative multiplier can invalidate the radial estimate

The even part of the solution has a positive definite Hessian. Ellipticity
therefore separates the Hessian of the reflected solution from that of
the negative solution. Homogeneity carries this obstruction to the origin.
-/

public section

open EndpointFN EndpointFN.Foundation Metric Set
open scoped ContDiff RealInnerProductSpace
namespace SignedExample

private theorem separated
    {L : ℝ} {F : Sym 8 → ℝ} (hF : elliptic 1 L F)
    {h : Point 8 → ℝ} {H : Point 8 → Sym 8}
    (hH : ∀ x ≠ 0, has_hessian h x (H x)) (hzero : ∀ x ≠ 0, F (H x) = 0)
    (heven : ∀ x, h (-x) + h x = (1/64 : ℝ) * ‖x‖ ^ (3/2 : ℝ))
    {u : Point 8} (hu : ‖u‖ = 1) : F (-H u) ≠ 0 := by
  have hu0 : u ≠ 0 := norm_pos_iff.mp (hu.symm ▸ zero_lt_one)
  have hr : has_hessian (fun y => h (-y)) u (H (-u)) := by
    have hh : has_hessian h ((-1 : ℝ) • u) (H (-u)) := by
      rw [neg_one_smul]
      exact hH _ (neg_ne_zero.mpr hu0)
    simpa using has_hessian_comp_smul (-1) hh
  obtain ⟨R,hR⟩ := exists_has_hessian
    (show ContDiffAt ℝ 2 (fun y : Point 8 => ‖y‖ ^ (3/2 : ℝ)) u from
      (contDiffAt_norm ℝ hu0).rpow_const_of_ne (norm_ne_zero_iff.mpr hu0))
  have hh := has_hessian_add hr (hH u hu0)
  have heq : H (-u) + H u = (1/64 : ℝ) • R := by
    change has_hessian (fun y => h (-y) + h y) u _ at hh
    rw [funext heven] at hh
    exact has_hessian_unique hh (has_hessian_const_mul hR _)
  have hl : 1 * (3/256 : ℝ) ≤ |F (-H u)| := by
    apply Profile.source_lower_of_definite (by norm_num) zero_lt_one hF
      (hzero _ (neg_ne_zero.mpr hu0)) (by norm_num) (σ := 1) (Or.inl rfl)
    intro z hz
    have hz' := abs_real_inner_le_norm u z
    rw [hu,hz,mul_one] at hz'
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hz' 2
    rw [sq_abs,one_pow] at hsq
    rw [show -H u - H (-u) = -((1/64 : ℝ) • R) by
      rw [← heq, add_comm, neg_add, sub_eq_add_neg]]
    change _ ≤ -1 * (z.ofLp ⬝ᵥ (-((1/64 : ℝ) • R.val)).mulVec z.ofLp)
    rw [Matrix.neg_mulVec, dotProduct_neg, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, radial_form hu hz hR]
    linarith only [hsq]
  intro he
  rw [he, abs_zero] at hl
  norm_num at hl

/-- All the profile hypotheses hold. The constant smooth weight -1 violates
the asserted estimate in every punctured neighborhood of the origin. -/
theorem negative_constant_fails :
    ∃ L : ℝ, 1 ≤ L ∧ ∃ F : Sym 8 → ℝ, elliptic 1 L F ∧
    (∀ (t : ℝ) (X : Sym 8), 0 < t → F (t • X) = t * F X) ∧
    let V := ball (0 : Point 8) 1 \ {0}
    ∃ h : Point 8 → ℝ, (∃ x ∈ V, h x ≠ 0) ∧ ContDiffOn ℝ ∞ h V ∧
      classical_source F V h (fun _ => 0) ∧
      (∀ (t : ℝ) (x : Point 8), 0 < t → x ∈ V → t • x ∈ V →
        h (t • x) = t ^ (1 + 1/2 : ℝ) * h x) ∧
      let φ : ℝ → ℝ := fun _ => -1
      ContDiffOn ℝ 2 φ (Ioo (0 : ℝ) 1) ∧
      ¬ ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ x ∈ V, ‖x‖ < δ →
        ∃ K : Sym 8, has_hessian (fun y => h y * φ ‖y‖) x K ∧
          |F K| ≤ C * (‖x‖ ^ (1/2 : ℝ) * |deriv φ ‖x‖| +
            ‖x‖ ^ (1 + 1/2 : ℝ) * |deriv (deriv φ) ‖x‖|) := by
  obtain ⟨L,hL,F,hF,hpos,h,H,hc,hH,hzero,hh,heven,hscale⟩ := perturbed_solution
  let u : Point 8 := EuclideanSpace.single 0 1
  have hu : ‖u‖ = 1 := by simp [u]
  have hu0 : u ≠ 0 := norm_pos_iff.mp (hu.symm ▸ zero_lt_one)
  refine ⟨L,hL,F,hF,hpos,h,?_,fun x hx => (hc x hx.2).contDiffWithinAt,
    ⟨isOpen_ball.sdiff isClosed_singleton, fun x hx => ⟨H x, hH x hx.2, (hzero x hx.2).symm⟩⟩,
    fun t x ht _ _ => hh t x ht, contDiffOn_const, ?_⟩
  · let y := (1/2 : ℝ) • u
    have hy : ‖y‖ = 1/2 := by simp [y,norm_smul,hu]
    have hy0 : y ≠ 0 := norm_pos_iff.mp (by rw [hy]; norm_num)
    by_contra! hn
    have ha := hn y ⟨mem_ball_zero_iff.mpr (by rw [hy]; norm_num),hy0⟩
    have hb := hn (-y) ⟨mem_ball_zero_iff.mpr (by rw [norm_neg,hy]; norm_num),neg_ne_zero.mpr hy0⟩
    have hh' := heven y
    rw [ha,hb,add_zero] at hh'
    exact (mul_pos (by norm_num : 0 < (1/64 : ℝ))
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr hy0) _)).ne hh'
  rintro ⟨C,δ,_,hδ,hb⟩
  obtain ⟨t,ht,hlt⟩ := exists_between (lt_min zero_lt_one hδ)
  have ht' : ‖t • u‖ = t := by rw [norm_smul,Real.norm_of_nonneg ht.le,hu,mul_one]
  have hx0 := smul_ne_zero ht.ne' hu0
  obtain ⟨K,hK,hb'⟩ := hb (t • u)
    ⟨mem_ball_zero_iff.mpr (ht'.trans_lt (lt_min_iff.mp hlt).1), hx0⟩ (ht'.trans_lt (lt_min_iff.mp hlt).2)
  have hk : K = -H (t • u) := by
    apply has_hessian_unique _ (has_hessian_neg (hH _ hx0))
    simpa only [mul_neg_one, Pi.neg_def] using hK
  simp only [deriv_const', abs_zero, mul_zero, add_zero] at hb'
  rw [hk,hscale t u ht hu0,← smul_neg,hpos _ _ (Real.rpow_pos_of_pos ht _)] at hb'
  exact (mul_ne_zero (Real.rpow_pos_of_pos ht _).ne'
    (separated hF hH hzero heven hu)) (abs_nonpos_iff.mp hb')

end SignedExample
end
