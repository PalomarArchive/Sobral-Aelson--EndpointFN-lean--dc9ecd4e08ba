module

public import EndpointFN.Analysis.GradientGlobal
public import EndpointFN.Frozen.Excess
import EndpointFN.Analysis.Excess
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Common estimates for the two interior gradient moduli

We enlarge the Taylor coefficient by a term of size R^(-(1+α)).
This also controls the absolute size of each slope, so the same constant
works for the comparison of two centers at every separation.
-/

public section

open Set Metric MeasureTheory
open scoped ENNReal

namespace EndpointFN.Endpoint

open EndpointFN.Analysis

variable {n : ℕ} {α σ R D C B M N : ℝ} {P w : ℝ → ℝ} {u f : Point n → ℝ}
  {x y z b : Point n} {W : Set (Point n)}

/-- Uniform control of the coefficient in an expansion on any of the interior balls. -/
theorem interior_taylor_coefficient_le {p : ℝ≥0∞}
    (hR : 0 < R) (hN : 0 ≤ N) (hsub : ball y R ⊆ W)
    (hu : eLpNorm u ⊤ (volume.restrict W) ≤ ENNReal.ofReal N)
    (hf : eLpNorm f p (volume.restrict W) ≤ ENNReal.ofReal N) :
    excess (ball y R) u / ENNReal.ofReal (R ^ (1 + α)) +
        ENNReal.ofReal (R ^ σ) * eLpNorm f p (volume.restrict (ball y R)) ≤
      ENNReal.ofReal ((1 / R ^ (1 + α) + R ^ σ) * N) := by
  have hμ := Measure.restrict_mono_set volume hsub
  have he := (excess_le_eLpNorm_top _ u).trans ((eLpNorm_mono_measure u hμ).trans hu)
  have hle := (eLpNorm_mono_measure f hμ).trans hf
  rw [add_mul, one_div_mul_eq_div, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by positivity)]
  exact add_le_add (ENNReal.div_le_div_right he _) (mul_le_mul_right hle _)

/-- A diameter-dependent monotone majorant turns a pointwise Taylor estimate into
simultaneous estimates on every smaller ball about the same point. -/
theorem expands_at_of_interior_taylor {θ : ℝ≥0∞} (hR : R ≤ D)
    (hw : MonotoneOn w (Icc 0 D)) (hw₀ : ∀ r ∈ Ioc 0 D, 0 ≤ w r)
    (hP : ∀ d ∈ Ioc 0 R, d ^ α * P d ≤ w d) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hM : C * B ≤ M) (hθ : θ ≤ ENNReal.ofReal B)
    (h : ∀ t ∈ ball y R, t ≠ y →
      ENNReal.ofReal (affineError u y b t) ≤
        ENNReal.ofReal (C * dist t y ^ (1 + α) * P (dist t y)) * θ) :
    expands_at u w R M y b := by
  intro r hr hrR t ht
  have hwr := hw₀ r ⟨hr, hrR.trans hR⟩
  have hM₀ := (mul_nonneg hC hB).trans hM
  have hnonneg : 0 ≤ M * r * w r := by positivity
  by_cases he : t = y
  · simpa [he, affineError] using hnonneg
  have hd := dist_pos.mpr he
  have hdr := (mem_ball.mp ht).le
  have hwd := (hP _ ⟨hd, hdr.trans hrR⟩).trans
    (hw ⟨hd.le, hdr.trans (hrR.trans hR)⟩ ⟨hr.le, hrR.trans hR⟩ hdr)
  apply (ENNReal.ofReal_le_ofReal_iff hnonneg).mp
  refine ((h t (ball_subset_ball hrR ht) he).trans (mul_le_mul_right hθ _)).trans ?_
  rw [← ENNReal.ofReal_mul' hB]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = C * B * dist t y * (dist t y ^ α * P (dist t y)) := by
      rw [Real.rpow_add hd, Real.rpow_one]
      ring
    _ ≤ C * B * dist t y * w r := mul_le_mul_of_nonneg_left hwd (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul hM hdr hd.le hM₀) hwr

/-- A single constant controls differences at both short and long distances.
At distance larger than R, estimate each slope on its own ball of radius R. -/
theorem norm_sub_gradient_le_of_interior_expansions
    (hR : 0 < R) (hRD : R ≤ D) (hN : 0 ≤ N)
    (hM : 1 / R ^ (1 + α) ≤ M)
    (hw : MonotoneOn w (Icc 0 D)) (hwR : R ^ α ≤ w R)
    (hu : MemLp u ⊤ (volume.restrict W)) (huN : (eLpNorm u ⊤ (volume.restrict W)).toReal ≤ N)
    (hx : ball x R ⊆ W) (hz : ball z R ⊆ W)
    (hex : expands_at u w R (M * N) x (gradient u x))
    (hez : expands_at u w R (M * N) z (gradient u z))
    (hd : 0 < dist x z) (hdD : dist x z ≤ D) :
    ‖gradient u x - gradient u z‖ ≤ 8 * (M * N) * w (dist x z) := by
  rcases le_or_gt (dist x z) R with hdR | hdR
  · exact norm_sub_le_of_expands_at hex hez hd hdR
  have hM₀ : 0 ≤ M := (by positivity : 0 ≤ 1 / R ^ (1 + α)).trans hM
  have hle : (eLpNorm u ⊤ (volume.restrict W)).toReal / R ≤ M * N * w R := by
    calc
      _ ≤ N / R := div_le_div_of_nonneg_right huN hR.le
      _ = 1 / R ^ (1 + α) * N * R ^ α := by
        rw [Real.rpow_add hR, Real.rpow_one, one_div_mul_eq_div, ← div_div,
          div_mul_cancel₀ _ (Real.rpow_pos_of_pos hR α).ne']
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hM hN) hwR (by positivity) (by positivity)
  have h₁ := norm_le_of_expands_at hu hR hx hex
  have h₂ := norm_le_of_expands_at hu hR hz hez
  have hwd := hw ⟨hR.le, hRD⟩ ⟨hd.le, hdD⟩ hdR.le
  refine (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  exact le_trans (by linarith only [hle] : _ ≤ 8 * (M * N) * w R)
    (mul_le_mul_of_nonneg_left hwd (by positivity))

end EndpointFN.Endpoint

end
