module

public import EndpointFN.Frozen.Point
public import EndpointFN.Frozen.Elliptic
import Mathlib.Tactic.Linarith

/-! # Detecting a definite perturbation by ellipticity

One ordered Pucci bound suffices. The opposite sign uses the same bound
after interchanging the two matrices. No oddness of the operator is used.
-/

public section
open scoped RealInnerProductSpace
namespace EndpointFN.Profile

variable {n : ℕ} {l L b : ℝ} {F : Sym n → ℝ} {X Y : Sym n}

private theorem pucci_definite (hn : 2 ≤ n) (hl : 0 < l) (hb : 0 ≤ b)
    (hq : ∀ z : Point n, ‖z‖ = 1 → b ≤ z.ofLp ⬝ᵥ X.val.mulVec z.ofLp) :
    l * b ≤ pucci l L X := by
  have hX : X.val.IsHermitian := X.property
  have he (i : Fin n) : b ≤ hX.eigenvalues i := by
    have h := hq (hX.eigenvectorBasis i) (hX.eigenvectorBasis.norm_eq_one i)
    have hu : (hX.eigenvectorBasis i).ofLp ⬝ᵥ (hX.eigenvectorBasis i).ofLp = 1 := by
      have h₀ := real_inner_self_eq_norm_sq (hX.eigenvectorBasis i)
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        hX.eigenvectorBasis.norm_eq_one, one_pow] at h₀
      exact h₀
    rwa [hX.mulVec_eigenvectorBasis, dotProduct_smul, hu, smul_eq_mul, mul_one] at h
  have h0 (i : Fin n) := hb.trans (he i)
  simp only [pucci, max_eq_left (h0 _), min_eq_right (h0 _), Finset.sum_const_zero,
    mul_zero, add_zero]
  exact mul_le_mul_of_nonneg_left ((he ⟨0,by omega⟩).trans
    (Finset.single_le_sum (f := hX.eigenvalues) (fun i _ => h0 i) (Finset.mem_univ _))) hl.le

theorem source_lower_of_definite (hn : 2 ≤ n) (hl : 0 < l)
    (hF : elliptic l L F) (hY : F Y = 0) (hb : 0 ≤ b)
    {σ : ℝ} (hs : σ = 1 ∨ σ = -1)
    (hq : ∀ z : Point n, ‖z‖ = 1 → b ≤ -σ * (z.ofLp ⬝ᵥ (X - Y).val.mulVec z.ofLp)) :
    l * b ≤ |F X| := by
  rcases hs with rfl|rfl
  · have hp : l * b ≤ pucci l L (Y - X) := by
      apply pucci_definite hn hl hb
      intro z hz
      rw [← neg_sub X Y]
      simpa only [show (-(X-Y)).val = -(X-Y).val from rfl, Matrix.neg_mulVec, dotProduct_neg, neg_one_mul] using hq z hz
    have h := hp.trans (hF.2 Y X).1
    rw [hY, zero_sub] at h
    exact h.trans (neg_le_abs _)
  · have hp : l * b ≤ pucci l L (X - Y) := by
      apply pucci_definite hn hl hb
      intro z hz
      simpa only [neg_neg, one_mul] using hq z hz
    have h := hp.trans (hF.2 X Y).1
    rw [hY, sub_zero] at h
    exact h.trans (le_abs_self _)

end EndpointFN.Profile
end
