module

public import EndpointFN.Frozen.LpSolution
public import EndpointFN.Frozen.Elliptic
import EndpointFN.Foundation.Quadratic
import EndpointFN.Foundation.CutoffProduct
import EndpointFN.Foundation.SmoothTest
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # A maximum principle and sums of Sobolev tests

Quadratic perturbations detect positive interior maxima. The Sobolev
test lemmas keep the weak Hessian of each perturbation explicit.
-/

public section

open Set MeasureTheory Filter
open scoped Topology

namespace EndpointFN.Foundation

variable {n : ℕ} {p : ℝ} {U : Set (Point n)}
  {u v : Point n → ℝ} {H J : Point n → Sym n}

/-- An elementary maximum principle with arbitrarily small quadratic perturbations. -/
theorem le_zero_of_no_quadratic_max (hk : IsCompact (closure U))
    (hu : ContinuousOn u (closure U)) (hb : ∀ x ∈ frontier U, u x ≤ 0)
    (hm : ∀ c : ℝ, 0 < c → ∀ x ∈ U,
      ¬ IsLocalMaxOn (fun y => u y + c * ‖y‖ ^ 2) U x) :
    ∀ x ∈ closure U, u x ≤ 0 := by
  intro x hx
  by_contra! hpos
  obtain ⟨R, _, hR⟩ := hk.isBounded.exists_pos_norm_le
  obtain ⟨c, hc, hcx⟩ := exists_pos_mul_lt hpos (R ^ 2)
  obtain ⟨y, hy, hym⟩ := hk.exists_isMaxOn ⟨x, hx⟩
    (hu.add (continuousOn_const.mul (continuous_norm.continuousOn.pow 2)) :
      ContinuousOn (fun y => u y + c * ‖y‖ ^ 2) (closure U))
  by_cases hyU : y ∈ U
  · exact hm c hc y hyU (hym.isLocalMaxOn.mono subset_closure)
  have hby := hb y ⟨hy, fun hi => hyU (interior_subset hi)⟩
  have hle : u x + c * ‖x‖ ^ 2 ≤ u y + c * ‖y‖ ^ 2 := hym hx
  have hry := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) (hR y hy) 2) hc.le
  linarith only [hcx, hby, hle, hry, mul_nonneg hc.le (sq_nonneg ‖x‖)]

/-- Addition uses the given representatives, including the Hessian entries. -/
theorem sobolev_test_add (hu : sobolev_test p U u H) (hv : sobolev_test p U v J) :
    sobolev_test p U (fun x => u x + v x) (fun x => H x + J x) := by
  obtain ⟨hp, hU, huc, hu, d, hd⟩ := hu
  obtain ⟨_, _, hvc, hv, e, he⟩ := hv
  refine ⟨hp, hU, huc.add hvc, local_lp_add hu hv, fun i x => d i x + e i x, ?_⟩
  intro i
  obtain ⟨hi, hw, hij⟩ := hd i
  obtain ⟨hi', hw', hij'⟩ := he i
  exact ⟨local_lp_add hi hi', weak_partial_add hw hw',
    fun j => ⟨local_lp_add (hij j).1 (hij' j).1, weak_partial_add (hij j).2 (hij' j).2⟩⟩

theorem sobolev_test_add_quadratic (hv : sobolev_test p U v H) (c : ℝ) :
    sobolev_test p U (fun x => v x + c * ‖x‖ ^ 2)
      (fun x => H x + (2*c) • (1 : Sym n)) :=
  sobolev_test_add hv (sobolev_test_of_contDiffOn hv.1 hv.2.1
    (contDiff_const.mul (contDiff_id.norm_sq ℝ)).contDiffOn
    (fun x _ => has_hessian_quadratic c x))

end EndpointFN.Foundation
end
