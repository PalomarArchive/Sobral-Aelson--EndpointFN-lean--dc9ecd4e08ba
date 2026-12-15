module

public import EndpointFN.Frozen.Point
public import EndpointFN.Frozen.Sym
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Lipschitz control of the trace along rays

For unit vectors u,v and nonnegative coefficients a,b, the distance
between au and bv dominates |a-b| and at least half of a times the
distance between u and v. This controls the homogeneous extension of
any Lipschitz scalar function on the unit sphere.
-/

public section

open EndpointFN Metric
open scoped NNReal

namespace EndpointFN.Cartan

variable {n : ℕ}

/-- Quantitative control of a degree-one extension from the unit sphere. -/
theorem exists_ray_bound {f : Point n → ℝ} {K : ℝ≥0}
    (hf : LipschitzOnWith K f (sphere 0 1)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u v : Point n, ‖u‖ = 1 → ‖v‖ = 1 →
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
        |a * f u - b * f v| ≤ B * ‖a • u - b • v‖ := by
  obtain ⟨M, hM⟩ := (isCompact_sphere _ _).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨2 * K + |M|, by positivity, ?_⟩
  intro u v hu hv a b ha hb
  have h₁ : |a - b| ≤ ‖a • u - b • v‖ := by
    simpa only [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, hu, hv, mul_one]
      using abs_norm_sub_norm_le (a • u) (b • v)
  have h₂ : a * ‖u - v‖ ≤ 2 * ‖a • u - b • v‖ := by
    have h := norm_sub_le (a • u - b • v) ((a - b) • v)
    rw [sub_smul, sub_sub_sub_cancel_right, ← smul_sub, norm_smul,
      Real.norm_of_nonneg ha, ← sub_smul, norm_smul, hv, mul_one, Real.norm_eq_abs] at h
    exact h.trans ((add_le_add_right h₁ _).trans_eq (two_mul _).symm)
  have hu' : u ∈ sphere (0 : Point n) 1 := mem_sphere_zero_iff_norm.mpr hu
  have hv' : v ∈ sphere (0 : Point n) 1 := mem_sphere_zero_iff_norm.mpr hv
  have hf' := hf.dist_le_mul u hu' v hv'
  rw [Real.dist_eq, dist_eq_norm u] at hf'
  have hvb : |f v| ≤ |M| := by
    rw [← Real.norm_eq_abs]
    exact (hM v hv').trans (le_abs_self M)
  have h₃ : |a * (f u - f v)| ≤ 2 * K * ‖a • u - b • v‖ := by
    rw [abs_mul, abs_of_nonneg ha]
    refine (mul_le_mul_of_nonneg_left hf' ha).trans ?_
    rw [← mul_assoc, mul_comm a, mul_assoc, mul_comm (2 : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left h₂ K.coe_nonneg
  have h₄ : |(a - b) * f v| ≤ |M| * ‖a • u - b • v‖ := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul hvb h₁ (abs_nonneg _) (abs_nonneg _)
  rw [show a * f u - b * f v = a * (f u - f v) + (a - b) * f v by ring, add_mul]
  exact (abs_add_le _ _).trans (add_le_add h₃ h₄)

/-- Specialization to traces of two Hessians with independent positive scalings. -/
theorem exists_trace_bound {H : Point n → Sym n}
    (htrace : ∃ K : ℝ≥0, LipschitzOnWith K (fun x : Point n => (H x).val.trace) (sphere 0 1)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u v : Point n, ‖u‖ = 1 → ‖v‖ = 1 →
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
        |(a • H u - b • H v).val.trace| ≤ B * ‖a • u - b • v‖ := by
  obtain ⟨K, hK⟩ := htrace
  obtain ⟨B, hB, h⟩ := exists_ray_bound hK
  refine ⟨B, hB, ?_⟩
  intro u v hu hv a b ha hb
  change |(a • (H u).val - b • (H v).val).trace| ≤ _
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  exact h u v hu hv a b ha hb

end EndpointFN.Cartan

end
