module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

/-! # Absorbing the replacement error with the original homogeneous coefficient -/

public section
open scoped ENNReal
namespace EndpointFN.Endpoint

theorem comparison_error {H α C t Z : ℝ} {U V E N : ℝ≥0∞}
    (hH : 1 ≤ H) (hα : 0 < α) (hC : 0 < C) (ht : 0 < t) (ht1 : t < 1)
    (hE : E ≤ ENNReal.ofReal C * (ENNReal.ofReal Z * N))
    (hU : U ≤ ENNReal.ofReal (H * t ^ (1 + α)) * (V + E) + E) :
    U ≤ ENNReal.ofReal (H * t ^ (1 + α)) * V +
        ENNReal.ofReal ((H + 1) * C * Z) * N := by
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  have hh : H * t ^ (1 + α) ≤ H :=
    mul_le_of_le_one_right hH0 (Real.rpow_le_one ht.le ht1.le (by positivity))
  apply hU.trans
  rw [mul_add, add_assoc]
  apply add_le_add_right
  rw [← add_one_mul, ENNReal.ofReal_mul (show 0 ≤ (H + 1) * C by positivity),
    ENNReal.ofReal_mul (by positivity : 0 ≤ H + 1),
    ENNReal.ofReal_add hH0 zero_le_one, ENNReal.ofReal_one, mul_assoc, mul_assoc]
  exact mul_le_mul' (add_le_add_left (ENNReal.ofReal_le_ofReal hh) _) hE

end EndpointFN.Endpoint
end
