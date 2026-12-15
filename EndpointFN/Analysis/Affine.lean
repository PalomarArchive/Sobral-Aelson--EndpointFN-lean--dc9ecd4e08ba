module

public import EndpointFN.Frozen.Excess
public import EndpointFN.Frozen.AffineError
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring

/-!
# Affine approximation on one ball

For §4, continuity upgrades the essential supremum bound to a
pointwise estimate. When the excess vanishes, use the closed finite-dimensional
space of affine restrictions in the topology of pointwise convergence.
-/

public section

open Set Metric MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace

namespace EndpointFN.Analysis

variable {n : ℕ} {y : Point n} {R δ : ℝ} {u : Point n → ℝ}

/-- A continuous function on an open set satisfies its essential bound at every point. -/
theorem abs_le_of_eLpNorm_top {U : Set (Point n)} (hU : IsOpen U) (hu : ContinuousOn u U)
    (hδ : 0 ≤ δ) (he : eLpNorm u ⊤ (volume.restrict U) ≤ ENNReal.ofReal δ) :
    ∀ x ∈ U, |u x| ≤ δ := by
  have hae : (fun x => |u x| ⊔ δ) =ᵐ[volume.restrict U] fun _ => δ := by
    filter_upwards [enorm_ae_le_eLpNormEssSup u (volume.restrict U)] with x hx
    apply sup_eq_right.mpr
    have h := hx.trans (eLpNormEssSup_le_eLpNorm_top.trans he)
    rwa [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff hδ] at h
  have h := Measure.eqOn_open_of_ae_eq hae hU (hu.abs.sup continuousOn_const) continuousOn_const
  exact fun x hx => (le_sup_left : |u x| ≤ |u x| ⊔ δ).trans_eq (h hx)

/-- A strict upper bound on the excess provides an affine approximation. -/
private theorem affine_approx_of_lt (hu : ContinuousOn u (ball y R)) (hδ : 0 < δ)
    (he : excess (ball y R) u < ENNReal.ofReal δ) :
    ∃ c : ℝ, ∃ p : Point n, ∀ x ∈ ball y R, |u x - (c + ⟪p, x - y⟫)| ≤ δ := by
  unfold excess at he
  obtain ⟨a, ha⟩ := iInf_lt_iff.mp he
  obtain ⟨p, hp⟩ := iInf_lt_iff.mp ha
  have hl : Continuous (fun x : Point n => a + ⟪p, x⟫) :=
    continuous_const.add (continuous_const.inner continuous_id)
  refine ⟨a + ⟪p, y⟫, p, fun x hx => ?_⟩
  rw [inner_sub_right, add_assoc, add_sub_cancel]
  exact abs_le_of_eLpNorm_top isOpen_ball (hu.sub hl.continuousOn) hδ.le hp.le x hx

/-- When the excess is zero the function agrees with a single affine function on the ball. -/
theorem affine_of_excess_eq_zero (hR : 0 < R) (hu : ContinuousOn u (ball y R))
    (he : excess (ball y R) u = 0) :
    ∃ p : Point n, ∀ x ∈ ball y R, u x = u y + ⟪p, x - y⟫ := by
  let L : ℝ × Point n →ₗ[ℝ] (ball y R → ℝ) :=
    { toFun := fun v x => v.1 + ⟪v.2, x.val - y⟫
      map_add' := by
        intro v w
        funext x
        change v.1 + w.1 + ⟪v.2 + w.2, x.val - y⟫ =
          v.1 + ⟪v.2, x.val - y⟫ + (w.1 + ⟪w.2, x.val - y⟫)
        rw [inner_add_left]
        ring
      map_smul' := by
        intro r v
        funext x
        change r * v.1 + ⟪r • v.2, x.val - y⟫ = r * (v.1 + ⟪v.2, x.val - y⟫)
        rw [real_inner_smul_left, mul_add] }
  have happrox : ∀ ε : ℝ, 0 < ε →
      ∃ c : ℝ, ∃ p : Point n, ∀ x ∈ ball y R, |u x - (c + ⟪p, x - y⟫)| ≤ ε := by
    intro ε hε
    exact affine_approx_of_lt hu hε (he.trans_lt (ENNReal.ofReal_pos.mpr hε))
  choose! c p hcp using happrox
  have hlim : Tendsto (fun ε => L (c ε, p ε)) (𝓝[>] (0 : ℝ))
      (𝓝 (fun x : ball y R => u x.val)) := by
    refine tendsto_pi_nhds.mpr fun x => Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [Ioo_mem_nhdsGT hε] with t ht
    rw [dist_comm, Real.dist_eq]
    exact (hcp t ht.1 x.val x.property).trans_lt ht.2
  have hmem : (fun x : ball y R => u x.val) ∈ L.range :=
    L.range.closed_of_finiteDimensional.mem_of_tendsto hlim
      (Eventually.of_forall fun ε => LinearMap.mem_range.mpr ⟨(c ε, p ε), rfl⟩)
  obtain ⟨v, hv⟩ := LinearMap.mem_range.mp hmem
  have hv' (x : Point n) (hx : x ∈ ball y R) : u x = v.1 + ⟪v.2, x - y⟫ :=
    (congrFun hv ⟨x, hx⟩).symm
  have hy := hv' y (mem_ball_self hR)
  rw [sub_self, inner_zero_right, add_zero] at hy
  refine ⟨v.2, fun x hx => ?_⟩
  rw [hy, hv' x hx]

/-- Choose a centered affine approximation even when the prescribed error is zero. -/
theorem affine_approx (hR : 0 < R) (hu : ContinuousOn u (ball y R)) (hδ : 0 ≤ δ)
    (hE : excess (ball y R) u ≤ ENNReal.ofReal δ) :
    ∃ c : ℝ, ∃ p : Point n, ∀ x ∈ ball y R, |u x - (c + ⟪p, x - y⟫)| ≤ 2 * δ := by
  rcases hδ.eq_or_lt with rfl | hδ'
  · rw [ENNReal.ofReal_zero] at hE
    obtain ⟨p, hp⟩ := affine_of_excess_eq_zero hR hu (le_antisymm hE bot_le)
    refine ⟨u y, p, fun x hx => ?_⟩
    rw [hp x hx, sub_self, abs_zero, mul_zero]
  · exact affine_approx_of_lt hu (mul_pos zero_lt_two hδ')
      (hE.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hδ).mpr (lt_two_mul_self hδ')))

/-- Replacing the constant term by the value at the center at most doubles the error. -/
theorem affine_slope_approx (hR : 0 < R) (hu : ContinuousOn u (ball y R)) (hδ : 0 ≤ δ)
    (hE : excess (ball y R) u ≤ ENNReal.ofReal δ) :
    ∃ p : Point n, ∀ x ∈ ball y R, affineError u y p x ≤ 4 * δ := by
  obtain ⟨c, p, hp⟩ := affine_approx hR hu hδ hE
  have hy := hp y (mem_ball_self hR)
  rw [sub_self, inner_zero_right, add_zero] at hy
  refine ⟨p, fun x hx => ?_⟩
  calc
    affineError u y p x = |(u x - (c + ⟪p, x - y⟫)) - (u y - c)| := by
      rw [affineError]
      congr 1
      ring
    _ ≤ _ := (abs_sub _ _).trans ((add_le_add (hp x hx) hy).trans_eq (by ring))

end EndpointFN.Analysis

end
