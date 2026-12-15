module

public import EndpointFN.Frozen.Excess
public import EndpointFN.Frozen.Recurrence
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Finite excess and the two-scale recurrence

In §4, the datum norm on each smaller ball is bounded by a
single ambient norm. We use the same reduction in §5.
-/

public section

open Set Metric MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace EndpointFN.Analysis

variable {n : ℕ} {x₀ : Point n} {R r : ℝ} {u f : Point n → ℝ}

/-- The zero affine function is an admissible competitor for the excess. -/
theorem excess_le_eLpNorm_top (U : Set (Point n)) (u : Point n → ℝ) :
    excess U u ≤ eLpNorm u ⊤ (volume.restrict U) := by
  unfold excess
  refine iInf_le_of_le (0 : ℝ) (iInf_le_of_le (0 : Point n) ?_)
  simp only [inner_zero_left, add_zero, sub_zero, le_refl]

/-- Continuity on the compact closed ball gives a finite essential bound on its interior. -/
theorem memLp_top_ball (hR : 0 < R) (hu : ContinuousOn u (closedBall x₀ R)) :
    MemLp u ⊤ (volume.restrict (ball x₀ R)) := by
  obtain ⟨a, _, ha⟩ := (isCompact_closedBall x₀ R).exists_isMaxOn
    ⟨x₀, mem_closedBall_self hR.le⟩ hu.norm
  refine memLp_top_of_bound
    ((hu.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball) ‖u a‖ ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  exact ha (ball_subset_closedBall hx)

/-- Both quantities entering the recurrence have uniform finite bounds up to radius `R`. -/
theorem excess_and_eLpNorm_bounds {q : ℝ≥0∞} (hR : 0 < R)
    (hu : ContinuousOn u (closedBall x₀ R)) (hf : MemLp f q (volume.restrict (ball x₀ R)))
    (hr : r ≤ R) :
    excess (ball x₀ r) u ≤ eLpNorm u ⊤ (volume.restrict (ball x₀ R)) ∧
    eLpNorm u ⊤ (volume.restrict (ball x₀ R)) < ⊤ ∧
    eLpNorm f q (volume.restrict (ball x₀ r)) ≤ eLpNorm f q (volume.restrict (ball x₀ R)) ∧
    eLpNorm f q (volume.restrict (ball x₀ R)) < ⊤ := by
  have hμ := Measure.restrict_mono_set volume (ball_subset_ball (x := x₀) hr)
  exact ⟨(excess_le_eLpNorm_top _ _).trans (eLpNorm_mono_measure u hμ),
    (memLp_top_ball hR hu).eLpNorm_lt_top, eLpNorm_mono_measure f hμ, hf.eLpNorm_lt_top⟩

/-- The two-scale inequality induces (6.1) with forcing amplitude `C` times the ambient norm. -/
theorem recurrence_of_excess_le {p H C β η : ℝ} (hR : 0 < R)
    (hu : ContinuousOn u (closedBall x₀ R))
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (ball x₀ R))) (hH : 1 ≤ H) (hC : 0 < C)
    (hstep : ∀ s r : ℝ, 0 < s → s < r → r ≤ R →
      excess (ball x₀ s) u ≤
        ENNReal.ofReal (H * (s / r) ^ β) * excess (ball x₀ r) u +
        ENNReal.ofReal (C * r ^ η) * eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball x₀ r))) :
    ∃ E : Ioc (0 : ℝ) R → ℝ≥0, (∀ s, (E s : ℝ≥0∞) = excess (ball x₀ s.val) u) ∧
      recurrence H β (C * (eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball x₀ R))).toReal)
        η E := by
  let E : Ioc (0 : ℝ) R → ℝ≥0 := fun s => (excess (ball x₀ s.val) u).toNNReal
  have hE (s : Ioc (0 : ℝ) R) : (E s : ℝ≥0∞) = excess (ball x₀ s.val) u := by
    obtain ⟨hle, hlt, _⟩ := excess_and_eLpNorm_bounds hR hu hf s.property.2
    exact ENNReal.coe_toNNReal (hle.trans_lt hlt).ne
  refine ⟨E, hE, ?_⟩
  intro s r hsr
  obtain ⟨_, _, hfr, hfR⟩ := excess_and_eLpNorm_bounds hR hu hf r.property.2
  have h₁ := mul_nonneg (zero_le_one.trans hH)
    (Real.rpow_nonneg (div_nonneg s.property.1.le r.property.1.le) β)
  have h₂ := mul_nonneg hC.le (Real.rpow_nonneg r.property.1.le η)
  rw [mul_right_comm C _ _]
  have hA := mul_nonneg h₁ (NNReal.coe_nonneg (E r))
  have hB := mul_nonneg h₂ (ENNReal.toReal_nonneg
    (a := eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball x₀ R))))
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg hA hB), ENNReal.ofReal_add hA hB,
    ENNReal.ofReal_mul h₁, ENNReal.ofReal_mul h₂, ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_coe_nnreal, hE, hE, ENNReal.ofReal_toReal hfR.ne]
  exact (hstep s.val r.val s.property.1 hsr r.property.2).trans
    (add_le_add_right (mul_le_mul_right hfr _) _)

end EndpointFN.Analysis

end
