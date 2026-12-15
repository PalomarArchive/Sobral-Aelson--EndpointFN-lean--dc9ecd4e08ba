module

public import EndpointFN.Frozen.WeakPartial
import EndpointFN.Foundation.WeakDifference
import EndpointFN.Foundation.PeanoDifference
import Mathlib.Topology.TietzeExtension
import Mathlib.Tactic.Linarith

/-! # Controlled Peano expansions give first and second weak derivatives

A continuous extension of the values on the closed double ball is used
only to define continuous translated functions. All bounds and limits
on the unit ball involve displacements of length less than one.
-/

public section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal RealInnerProductSpace

namespace EndpointFN.Foundation

variable {n : ℕ} {p ρ : ℝ} {v F : Point n → ℝ}
  {d : Point n → Point n} {A : Point n → Point n →L[ℝ] Point n}

/-- The expansion coefficients themselves are the weak derivatives, with
the same pointwise majorant controlling every coordinate in Lᵖ. -/
theorem weak_partials_of_peano (hp : 1 ≤ p) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hv : ContinuousOn v (closedBall 0 2))
    (hF : MemLp F (ENNReal.ofReal p) (volume.restrict (ball 0 1)))
    (hA : ∀ x a b, ⟪A x a, b⟫ = ⟪A x b, a⟫)
    (hjet : ∀ᵐ x ∂volume.restrict (ball 0 1), ‖d x‖ ≤ F x ∧
      (∀ z, ‖z‖ < ρ → |v (x + z) - v x - ⟪d x, z⟫| ≤ F x * ‖z‖ ^ 2) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ z in 𝓝 (0 : Point n),
        |v (x + z) - v x - ⟪d x, z⟫ - (1/2 : ℝ) * ⟪A x z, z⟫| ≤ ε * ‖z‖ ^ 2)) :
    ∀ i : Fin n,
      weak_partial (ball 0 1) v (fun x => ⟪d x, EuclideanSpace.single i 1⟫) i ∧
      eLpNorm (fun x => ⟪d x, EuclideanSpace.single i 1⟫) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1)) ≤
        10 * eLpNorm F (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ∧
      ∀ j : Fin n,
        weak_partial (ball 0 1) (fun x => ⟪d x, EuclideanSpace.single i 1⟫)
          (fun x => ⟪A x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫) j ∧
        eLpNorm (fun x => ⟪A x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫)
          (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤
          10 * eLpNorm F (ENNReal.ofReal p) (volume.restrict (ball 0 1)) := by
  let μ := volume.restrict (ball (0 : Point n) 1)
  have : IsFiniteMeasure (volume.restrict (ball (0 : Point n) 1)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let V : C(↥(closedBall (0 : Point n) 2), ℝ) :=
    ⟨_, continuousOn_iff_continuous_domRestrict.mp hv⟩
  obtain ⟨u, hu⟩ := ContinuousMap.exists_restrict_eq isClosed_closedBall V
  have he : EqOn u v (closedBall 0 2) := fun x hx => ContinuousMap.congr_fun hu ⟨x, hx⟩
  have hbu : ball (0 : Point n) 1 ⊆ closedBall 0 2 :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
  have hj : ∀ᵐ x ∂μ, ‖d x‖ ≤ F x ∧
      (∀ z, ‖z‖ < ρ → |u (x + z) - u x - ⟪d x, z⟫| ≤ F x * ‖z‖ ^ 2) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ z in 𝓝 (0 : Point n),
        |u (x + z) - u x - ⟪d x, z⟫ - (1/2 : ℝ) * ⟪A x z, z⟫| ≤ ε * ‖z‖ ^ 2) := by
    filter_upwards [hjet, ae_restrict_mem (μ := volume) measurableSet_ball] with x hx hxb
    have hshift (z : Point n) (hz : ‖z‖ < ρ) : u (x + z) = v (x + z) := by
      apply he
      rw [mem_closedBall_zero_iff]
      exact (norm_add_le x z).trans (by linarith only [mem_ball_zero_iff.mp hxb, hz, hρ1])
    refine ⟨hx.1, fun z hz => ?_, fun ε hε => ?_⟩
    · rw [hshift z hz, he (hbu hxb)]
      exact hx.2.1 z hz
    · filter_upwards [hx.2.2 ε hε, ball_mem_nhds (0 : Point n) hρ] with z hz hz'
      rwa [hshift z (mem_ball_zero_iff.mp hz'), he (hbu hxb)]
  let e (i : Fin n) : Point n := EuclideanSpace.single i 1
  have he1 (i : Fin n) : ‖e i‖ = 1 := by
    simp only [e, EuclideanSpace.single, PiLp.norm_single, norm_one]
  have hvi : IntegrableOn v (ball 0 1) :=
    (hv.integrableOn_compact (isCompact_closedBall _ _)).mono_set hbu
  intro i
  let g (x : Point n) := ⟪d x, e i⟫
  let Q (t : ℝ) (x : Point n) := t⁻¹ * (u (x + t • e i) - u x)
  have hQc (t) : Continuous (Q t) :=
    continuous_const.mul ((u.continuous.comp (continuous_add_const _)).sub u.continuous)
  have hQ : ∀ᵐ x ∂μ,
      (∀ t ∈ Ioo (0 : ℝ) (ρ / 2), ‖Q t x‖ ≤ 10 * F x) ∧
      Tendsto (fun t => Q t x) (𝓝[>] 0) (𝓝 (g x)) := by
    filter_upwards [hj] with x hx using
      first_difference_of_quadratic_bound hρ hρ1 (he1 i) hx.1 hx.2.1
  have hv0 : ∀ᵐ x ∂μ,
      (∀ _t ∈ Ioo (0 : ℝ) (ρ / 2), ‖u x‖ ≤ ‖v x‖) ∧
      Tendsto (fun _ : ℝ => u x) (𝓝[>] 0) (𝓝 (v x)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_ball] with x hx
    rw [he (hbu hx)]
    exact ⟨fun _ _ => le_rfl, tendsto_const_nhds⟩
  obtain ⟨hwi, hni⟩ := weak_partial_of_moving_difference (u := fun _ => ⇑u)
    (e := e i) (i := i) (w := g) rfl (he1 i) hp (half_pos hρ) hF hvi hvi.norm
    (fun _ => u.continuous) hv0 hQ
  refine ⟨hwi, hni, ?_⟩
  have hgi : IntegrableOn g (ball 0 1) := by
    have hgm : MemLp g (ENNReal.ofReal p) μ :=
      memLp_iff.mpr (hni.trans_lt (ENNReal.mul_lt_top (by norm_num) hF.eLpNorm_lt_top))
    exact hgm.integrable (ENNReal.one_le_ofReal.mpr hp)
  intro j
  refine weak_partial_of_moving_difference (e := e j) rfl (he1 j) hp (half_pos hρ) hF
    hgi ((hF.const_mul 10).integrable (ENNReal.one_le_ofReal.mpr hp)) hQc hQ ?_
  filter_upwards [hj] with x hx
  exact mixed_difference_of_peano (he1 i) (he1 j) ((norm_nonneg _).trans hx.1)
    (hA x) hx.2.1 hx.2.2

end EndpointFN.Foundation

end
