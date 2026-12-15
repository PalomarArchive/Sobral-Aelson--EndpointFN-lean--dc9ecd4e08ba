module

public import EndpointFN.Frozen.InFamily
public import EndpointFN.Frozen.LpSolution
public import EndpointFN.Endpoint.Amplitude
import EndpointFN.Foundation.ScaledReplacement
import EndpointFN.Foundation.ReplacementBound
import EndpointFN.Endpoint.ScaledSolution
import EndpointFN.Endpoint.ScalingNorms
import EndpointFN.Endpoint.ComparisonError
import Mathlib.Tactic.Positivity

/-! # Lemma 3.2 for a single operator

The comparison constant is fixed before the operator and its homogeneous
estimate. Taking two infima handles arbitrarily small or zero excess.
-/

public section
open Set Metric MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace EndpointFN.Endpoint

variable {n : ℕ} {l L p H : ℝ}

theorem two_scale_for_operator (hn : 2 ≤ n) (hl : 0 < l) (hlL : l ≤ L)
    (hH : 1 ≤ H) (hp : (n : ℝ) ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ α : ℝ, 0 < α → ∀ F : Sym n → ℝ, in_family l L F →
      (∀ h : Point n → ℝ, (∃ M : ℝ, ∀ x ∈ ball (0 : Point n) 1, |h x| ≤ M) →
        homogeneous_solution F (ball 0 1) h → ∀ t : ℝ, 0 < t → t < 1 →
          excess (ball 0 t) h ≤ ENNReal.ofReal (H * t ^ (1 + α)) *
            eLpNorm h ⊤ (volume.restrict (ball 0 1))) →
      ∀ (x : Point n) (R : ℝ), 0 < R → ∀ u f : Point n → ℝ,
        ContinuousOn u (closedBall x R) →
        MemLp f (ENNReal.ofReal p) (volume.restrict (ball x R)) →
        lp_solution p F (ball x R) u f →
        ∀ s r : ℝ, 0 < s → s < r → r ≤ R →
          excess (ball x s) u ≤
            ENNReal.ofReal (H * (s / r) ^ (1 + α)) * excess (ball x r) u +
            ENNReal.ofReal (C * r ^ (2 - (n : ℝ) / p)) *
              eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball x r)) := by
  obtain ⟨C,hC,hcmp⟩ := Foundation.homogeneous_replacement n l L p hn hl hlL hp
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  refine ⟨(H + 1) * C, by positivity, ?_⟩
  intro α hα F hF hdec x R _ u f hu hf hsol s r hs hsr hrR
  have hr := hs.trans hsr
  have hp0 : 0 < p := lt_of_lt_of_le (by exact_mod_cast (show 0 < n by omega)) hp
  have ht := div_pos hs hr
  have ht1 := (div_lt_one hr).mpr hsr
  have hcoef : 0 < H * (s / r) ^ (1 + α) := mul_pos hH0 (Real.rpow_pos_of_pos ht _)
  conv_rhs => lhs; rhs; unfold excess
  simp_rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr hcoef).ne' ENNReal.ofReal_ne_top,
    ENNReal.iInf_add]
  refine le_iInf fun a => le_iInf fun b => ?_
  let T := fun y : Point n => x + r • y
  let w := fun y => u (T y) - (a + ⟪b, T y⟫)
  let G := fun X : Sym n => r ^ 2 * F ((r ^ 2)⁻¹ • X)
  let g := fun y => r ^ 2 * f (T y)
  obtain ⟨hG,hw,h,hc,hb,hh,he⟩ := Foundation.exists_scaled_replacement hn hl hF hr hrR hu a b
  obtain ⟨hg,hgn⟩ := scaled_source_norm hr hrR hp0 hf
  have hcmp' := hcmp G hG g w h hg hw hc (lp_solution_scale hr hrR hsol a b) hh he
  rw [hgn] at hcmp'
  have hd := homogeneous_bound_rescale (sq_pos_of_pos hr) hdec hb hh _ ht ht1
  apply comparison_error hH hα hC ht ht1 hcmp'
  have hwex := excess_scaled_sub_affine hr u x a b (s / r)
  rw [div_mul_cancel₀ _ hr.ne'] at hwex
  rw [← hwex, ← eLpNorm_scaled_sub_affine hr u x a b]
  apply (excess_le_add_dist ht1.le w h).trans
  exact add_le_add_left (hd.trans (mul_le_mul_right (eLpNorm_le_add_dist w h) _)) _

end EndpointFN.Endpoint
end
