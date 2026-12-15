module

public import EndpointFN.Analysis.Excess
public import EndpointFN.Frozen.AffineError
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From the scalar iteration to one Taylor plane

Both regimes use the same conversion between real and extended norms.
The iteration and reconstruction constants are independent of the ball.
-/

public section
open Set Metric MeasureTheory
open scoped ENNReal NNReal
namespace EndpointFN.Endpoint

variable {n : ℕ} {p α H C η B K R : ℝ} {x₀ : Point n} {u f : Point n → ℝ}

theorem weighted_expansion (hH : 1 ≤ H) (hC : 0 < C) (hB : 0 < B) (hK : 0 < K)
    (hR : 0 < R) (hu : ContinuousOn u (closedBall x₀ R))
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (ball x₀ R)))
    (hstep : ∀ s r : ℝ, 0 < s → s < r → r ≤ R →
      excess (ball x₀ s) u ≤
        ENNReal.ofReal (H * (s / r) ^ (1 + α)) * excess (ball x₀ r) u +
        ENNReal.ofReal (C * r ^ η) * eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball x₀ r)))
    (W : ℝ → ℝ) (hw : ∀ s ∈ Ioc 0 R, 0 ≤ W s)
    (hiter : ∀ A : ℝ, 0 ≤ A → ∀ E : Ioc (0 : ℝ) R → ℝ≥0, recurrence H (1 + α) A η E →
      ∀ s : Ioc (0 : ℝ) R, (E s : ℝ) ≤
        B * ((E ⟨R,hR,le_rfl⟩ : ℝ) / R ^ (1 + α) + A * R ^ (η - (1 + α))) *
          s.val ^ (1 + α) * W s.val)
    (hrec : ∀ M : ℝ, 0 ≤ M → ContinuousOn u (ball x₀ R) →
      (∀ s ∈ Ioc 0 R, excess (ball x₀ s) u ≤ ENNReal.ofReal (M * s ^ (1 + α) * W s)) →
      ∃ b : Point n, HasGradientAt u b x₀ ∧ affineError u x₀ b x₀ = 0 ∧
        (∀ s ∈ Ioc 0 R, ∀ x ∈ ball x₀ s,
          affineError u x₀ b x ≤ K * M * s ^ (1 + α) * W s) ∧
        ∀ x ∈ ball x₀ R, x ≠ x₀ →
          affineError u x₀ b x ≤ K * M * dist x x₀ ^ (1 + α) * W (dist x x₀)) :
    let θ := excess (ball x₀ R) u / ENNReal.ofReal (R ^ (1 + α)) +
      ENNReal.ofReal (R ^ (η - (1 + α))) *
        eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball x₀ R))
    let D := K * B * (1 + C)
    ∃ b : Point n, HasGradientAt u b x₀ ∧ affineError u x₀ b x₀ = 0 ∧
      (∀ s : ℝ, 0 < s → s ≤ R → ∀ x ∈ ball x₀ s,
        ENNReal.ofReal (affineError u x₀ b x) ≤ ENNReal.ofReal (D * s ^ (1 + α) * W s) * θ) ∧
      ∀ x ∈ ball x₀ R, x ≠ x₀ →
        ENNReal.ofReal (affineError u x₀ b x) ≤
          ENNReal.ofReal (D * dist x x₀ ^ (1 + α) * W (dist x x₀)) * θ := by
  intro θ D
  obtain ⟨E,hE,hrecurr⟩ := Analysis.recurrence_of_excess_le hR hu hf hH hC hstep
  let N := eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball x₀ R))
  let X := (E ⟨R,hR,le_rfl⟩ : ℝ) / R ^ (1 + α)
  let Y := R ^ (η - (1 + α)) * N.toReal
  have hX : 0 ≤ X := div_nonneg (NNReal.coe_nonneg _) (Real.rpow_nonneg hR.le _)
  have hY : 0 ≤ Y := mul_nonneg (Real.rpow_nonneg hR.le _) ENNReal.toReal_nonneg
  have hθ : ENNReal.ofReal (X + Y) = θ := by
    unfold θ X Y
    rw [ENNReal.ofReal_add hX hY, ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hR _),
      ENNReal.ofReal_coe_nnreal, hE, ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _),
      ENNReal.ofReal_toReal (show N ≠ ⊤ from hf.eLpNorm_ne_top)]
  let M := B * (X + C * N.toReal * R ^ (η - (1 + α)))
  have hM : 0 ≤ M := by unfold M; positivity
  have he : ∀ s ∈ Ioc 0 R, excess (ball x₀ s) u ≤ ENNReal.ofReal (M * s ^ (1 + α) * W s) := by
    intro s hs
    have hi := hiter _ (mul_nonneg hC.le ENNReal.toReal_nonneg) E hrecurr ⟨s,hs⟩
    simpa only [ENNReal.ofReal_coe_nnreal, hE] using ENNReal.ofReal_le_ofReal hi
  obtain ⟨b,hd,hzero,hball,hpt⟩ := hrec M hM (hu.mono ball_subset_closedBall) he
  have hD : K * M ≤ D * (X + Y) := by
    have ht : X + C * Y ≤ (1 + C) * (X + Y) := by
      calc
        _ ≤ X + C * Y + (Y + C * X) := le_add_of_nonneg_right
          (add_nonneg hY (mul_nonneg hC.le hX))
        _ = _ := by ring
    unfold D M
    rw [mul_right_comm C N.toReal, mul_assoc C, ← mul_assoc K B, mul_assoc (K * B)]
    exact mul_le_mul_of_nonneg_left ht (mul_pos hK hB).le
  have hconv (s : ℝ) (hs : s ∈ Ioc 0 R) (x : Point n)
      (h : affineError u x₀ b x ≤ K * M * s ^ (1 + α) * W s) :
      ENNReal.ofReal (affineError u x₀ b x) ≤ ENNReal.ofReal (D * s ^ (1 + α) * W s) * θ := by
    rw [← hθ, ← ENNReal.ofReal_mul' (add_nonneg hX hY)]
    apply ENNReal.ofReal_le_ofReal
    apply h.trans
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD
      (Real.rpow_nonneg hs.1.le (1 + α))) (hw s hs)).trans
    exact le_of_eq (by ring)
  exact ⟨b,hd,hzero,fun s hs hsR x hx => hconv s ⟨hs,hsR⟩ x (hball s ⟨hs,hsR⟩ x hx),
    fun x hx hne => hconv _ ⟨dist_pos.mpr hne,(mem_ball.mp hx).le⟩ x (hpt x hx hne)⟩

end EndpointFN.Endpoint
end
