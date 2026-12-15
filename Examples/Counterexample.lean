module

public import EndpointFN

/-! # The scalar majorant at the power threshold (§7)

With n = 2, α = 1/2 and p = 4, the logarithmic exponent decides strong
integrability near zero. These examples concern the majorant alone.
-/

public section

open EndpointFN MeasureTheory Metric

namespace Counterexample

/-- The radial majorant on the punctured unit ball, with arbitrary values elsewhere. -/
@[expose] noncomputable def majorant (m : ℝ) (outside : Point 2 → ℝ) (x : Point 2) : ℝ := by
  classical
  exact if x ∈ ball (0 : Point 2) 1 \ {0} then
    ‖x‖ ^ ((1 : ℝ) / 2 - 1) * (1 + Real.log (1 / ‖x‖)) ^ (m - 1)
  else outside x

theorem majorant_eq (m : ℝ) (outside : Point 2 → ℝ)
    (x : Point 2) (hx : x ∈ ball (0 : Point 2) 1 \ {0}) :
    majorant m outside x =
      ‖x‖ ^ ((1 : ℝ) / 2 - 1) * (1 + Real.log (1 / ‖x‖)) ^ (m - 1) := by
  exact ite_eq_left hx

/-- At m = 1/2, strong local membership holds despite equality in the power test. -/
theorem memLp_at_power_equality (outside : Point 2 → ℝ) :
    0 < (1 : ℝ) / 2 ∧
    (4 : ℝ) * (1 - 1 / 2) = 2 ∧ (4 : ℝ) * (1 / 2 - 1) = -2 ∧
    ∃ R : ℝ, 0 < R ∧ R < 1 ∧
      MemLp (majorant (1 / 2) outside) (ENNReal.ofReal 4)
        (volume.restrict (ball (0 : Point 2) R)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  apply (EndpointFN.Analysis.S4_radial_criterion 2 (1 / 2) (1 / 2) 4
    le_rfl (by norm_num) (by norm_num) (by norm_num) _ (majorant_eq _ outside)).mpr
  norm_num

/-- At m = 3/4, the logarithmic exponent reaches the divergent boundary. -/
theorem not_memLp_at_log_equality (outside : Point 2 → ℝ) :
    (4 : ℝ) * (3 / 4 - 1) = -1 ∧
    ¬ ∃ R : ℝ, 0 < R ∧ R < 1 ∧
      MemLp (majorant (3 / 4) outside) (ENNReal.ofReal 4)
        (volume.restrict (ball (0 : Point 2) R)) := by
  refine ⟨by norm_num, ?_⟩
  rw [EndpointFN.Analysis.S4_radial_criterion 2 (1 / 2) (3 / 4) 4
    le_rfl (by norm_num) (by norm_num) (by norm_num) _ (majorant_eq _ outside)]
  norm_num

end Counterexample
