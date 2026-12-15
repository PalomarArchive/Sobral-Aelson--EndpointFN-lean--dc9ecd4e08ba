module

public import EndpointFN.Foundation.PerronRhsBasic
public import EndpointFN.Frozen.Pucci
import EndpointFN.Foundation.BoundaryBarriers
import EndpointFN.Foundation.PerronTest
import EndpointFN.Foundation.PerronTranslation
import EndpointFN.Foundation.Pucci
import EndpointFN.Foundation.PucciFamily
import EndpointFN.Foundation.Quadratic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Ring

/-! # Quantitative center estimate for a strict Pucci subsolution -/

public section

open Set Metric

namespace EndpointFN.Foundation

/-- A strictly positive source forces a quadratic drop from a sphere bound.
The comparison quadratic has constant Pucci value equal to the source. -/
theorem strict_ball_drop {n : ℕ} {l L ε r b : ℝ} {x : Point n} {w : Point n → ℝ}
    (hn : 0 < n) (hl : 0 < l) (hlL : l ≤ L) (hε : 0 < ε) (hr : 0 < r)
    (hwc : ContinuousOn w (closedBall x r))
    (hw : ordinary_subsolution_rhs (pucci L l) (ball x r) w (fun _ => ε))
    (hb : ∀ y ∈ sphere x r, w y ≤ b) :
    w x ≤ b - (ε / (2 * L * n)) * r ^ 2 := by
  let a := ε / (2 * L * n)
  let q := fun y : Point n => a * ‖y - x‖ ^ 2 + (b - a * r ^ 2)
  have hL := hl.trans_le hlL
  have ha : 0 < a := by unfold a; positivity
  have hq : ContDiff ℝ 2 q :=
    (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)).add contDiff_const
  have hH (y) : has_hessian q y ((2 * a) • (1 : Sym n)) := by
    apply has_hessian_add_const
    simpa only [sub_add_cancel] using has_hessian_translate (has_hessian_quadratic a (y - x)) x
  have he : pucci L l ((2 * a) • (1 : Sym n)) = ε := by
    have hi : ((2 * a) • (1 : Sym n)).val.PosSemidef :=
      Matrix.PosSemidef.one.smul (by positivity : 0 ≤ 2 * a)
    rw [pucci_of_posSemidef _ _ hi]
    change L * Matrix.trace ((2 * a) • (1 : Matrix (Fin n) (Fin n) ℝ)) = ε
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
      show L * (2 * a * n) = a * (2 * L * n) by ring]
    exact div_mul_cancel₀ ε (by positivity)
  have hF := in_family_pucci_max (n := n) hl hlL
  have hshift : elliptic l L (fun H : Sym n => pucci L l H - ε) := by
    refine ⟨hF.1.1.sub continuous_const, fun A B => ?_⟩
    rw [sub_sub_sub_cancel_right]
    exact hF.1.2 A B
  have hk : IsCompact (closure (ball x r)) := by
    rw [closure_ball _ hr.ne']
    exact isCompact_closedBall _ _
  have hbd (y) (hy : y ∈ frontier (ball x r)) : w y ≤ q y := by
    rw [frontier_ball _ hr.ne'] at hy
    have hy' : ‖y - x‖ = r := by simpa only [mem_sphere, dist_eq_norm] using hy
    exact (hb y hy).trans_eq (by unfold q; rw [hy']; ring)
  have hs := ordinary_subsolution_shift_of_rhs (m := ε) hw (fun _ _ => le_rfl)
  have h := ordinary_subsolution_le_smooth hn hl hshift hk hs
    (by rwa [closure_ball _ hr.ne']) hq.continuous.continuousOn hq.contDiffOn
    (fun y _ => ⟨_, hH y, sub_nonpos.mpr he.le⟩) hbd x (subset_closure (mem_ball_self hr))
  simpa [q, a] using h

end EndpointFN.Foundation

end
