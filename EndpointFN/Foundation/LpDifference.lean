module

public import EndpointFN.Foundation.LpSubsolution
public import EndpointFN.Frozen.InFamily
import EndpointFN.Foundation.Maximum
import EndpointFN.Foundation.OrdinaryDifference
import EndpointFN.Foundation.Pucci
import EndpointFN.Foundation.PucciFamily
import EndpointFN.Foundation.PucciSupport
import EndpointFN.Foundation.Quadratic
import EndpointFN.Foundation.SmoothABPDual
import EndpointFN.Foundation.ZeroEquation
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Algebra.Order.Star.Real

/-! # Both Pucci inequalities used in Lemma 3.1

It suffices that the comparison function solve the homogeneous equation.
Subtract a Sobolev barrier, keep a strict quadratic margin and use the
ordinary difference result. No smoothness of either solution is required.
-/

public section

open MeasureTheory Set Filter

namespace EndpointFN.Foundation

variable {n : ℕ} {p l L : ℝ} {F : Sym n → ℝ} {U : Set (Point n)}
  {u h g : Point n → ℝ}

private theorem pucci_identity_shift (c : ℝ) (hc : 0 ≤ c) :
    pucci L l (c • (1 : Sym n)) = L * (c * (n : ℝ)) := by
  have hi : ((c • (1 : Sym n)).val).PosSemidef := Matrix.PosSemidef.one.smul hc
  rw [pucci_of_posSemidef _ _ hi]
  change L * Matrix.trace (c • (1 : Matrix (Fin n) (Fin n) ℝ)) = _
  rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]

/-- One Sobolev-tested equation and one dual ordinary subsolution suffice. -/
theorem lp_pucci_of_dual_sum (hn : 0 < n) (hl : 0 < l) (hlL : l ≤ L)
    (hF : elliptic l L F) (hu : lp_subsolution p F U u g)
    (hh : ordinary_subsolution (fun X => -F (-X)) U h) :
    lp_subsolution p (pucci L l) U (u+h) g := by
  refine ⟨hu.1, hu.2.1, hu.2.2.1.add hh.2.1, ?_⟩
  intro V hV hVU v H hv ε hε hb y hy hm
  obtain ⟨c, hc, hsmall⟩ := exists_pos_mul_lt hε (L * (2 * (n : ℝ)))
  have hc' : 0 ≤ 2*c := by positivity
  have hs := ordinary_subsolution_sub_barrier hF hu hVU (sobolev_test_add_quadratic hv c) (by
    filter_upwards [hb] with z hz
    apply (pucci_triangle hlL (H z) ((2*c) • (1 : Sym n))).trans
    rw [pucci_identity_shift _ hc']
    linarith only [hz, hsmall])
  have ht := pucci_subsolution_of_dual_sum hn hl hlL hF hs
    (restrict_ordinary_subsolution hh hV hVU)
  have hd : ContDiff ℝ 2 (fun z : Point n => -c * ‖z‖ ^ 2) :=
    contDiff_const.mul (contDiff_id.norm_sq ℝ)
  have ha := ht.2.2 y hy _ hd.contDiffAt _ (has_hessian_quadratic (-c) y)
  have he : u - (fun z => v z + c * ‖z‖ ^ 2) + h - (fun z => -c * ‖z‖ ^ 2) = (u+h)-v := by
    funext z
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  rw [he, mul_neg, neg_smul, pucci_neg, pucci_identity_shift _ hc'] at ha
  exact (neg_lt_zero.mpr (show 0 < l * (2*c*n) by positivity)).not_ge (ha hm)

/-- The difference and its negative satisfy the two claimed inequalities
with the same representative of the absolute value. -/
theorem lp_pucci_replacement_difference (hn : 0 < n) (hl : 0 < l) (hlL : l ≤ L)
    (hF : in_family l L F) (hu : lp_solution p F U u g)
    (hh : homogeneous_solution F U h) :
    lp_subsolution p (pucci L l) U (u-h) (fun x => -|g x|) ∧
    lp_subsolution p (pucci L l) U (-(u-h)) (fun x => -|g x|) := by
  have hs := lp_pucci_of_dual_sum hn hl hlL hF.1
    (lp_subsolution_of_solution hu) (ordinary_subsolution_neg_of_homogeneous hh)
  have hd : ordinary_subsolution (fun X => - -F (- -X)) U h := by
    simp only [neg_neg]
    exact ⟨hh.1, hh.2.1, fun x hx v hv J hJ => (hh.2.2 x hx v hv J hJ).1⟩
  have ht := lp_pucci_of_dual_sum hn hl hlL (in_family_neg hF).1
    (lp_subsolution_neg_of_solution hu) hd
  rw [show u-h = u + -h by abel, show -(u + -h) = -u + h by abel]
  exact ⟨lp_subsolution_of_le hs (Eventually.of_forall fun x => neg_abs_le _),
    lp_subsolution_of_le ht (Eventually.of_forall fun x => neg_le_neg (le_abs_self _))⟩

/-- The homogeneous comparison function also solves the same Sobolev-tested
equation with any representative of zero at the original exponent. -/
theorem replacement_same_exponent (hn : 2 ≤ n) (hl : 0 < l) (hlL : l ≤ L)
    (hp : (n : ℝ) ≤ p) (hF : in_family l L F)
    (hu : lp_solution p F U u g) (hh : homogeneous_solution F U h)
    {q : Point n → ℝ} (hq : q =ᵐ[volume.restrict U] (fun _ => 0)) :
    lp_solution p F U u g ∧ lp_solution p F U h q :=
  ⟨hu, (lp_ae_zero_iff_homogeneous hn hl hlL hp hF hu.2.1 hq).mpr hh⟩

end EndpointFN.Foundation
end
