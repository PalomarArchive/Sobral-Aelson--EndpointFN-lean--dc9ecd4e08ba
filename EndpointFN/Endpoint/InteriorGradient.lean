module

public import EndpointFN.Endpoint.InteriorEstimate
import EndpointFN.Analysis.GaugeEnvelope

/-! # The two interior gradient estimates

For fixed homogeneous data the Taylor estimate is the only PDE input.
Each modulus is first obtained on the union of the interior balls.
Enlarging the integration domain then gives the respective corollary.
-/

public section

open Set Metric MeasureTheory
open scoped ENNReal

namespace EndpointFN.Endpoint

open EndpointFN.Analysis

variable {n : ℕ} {l L p α m A : ℝ}

private theorem monotoneOn_of_modulus {w : ℝ → ℝ} {D : ℝ}
    (hw : is_modulus (ENNReal.ofReal D) w) : MonotoneOn w (Icc 0 D) :=
  hw.2.1.mono fun _ hd => ⟨hd.1, ENNReal.ofReal_le_ofReal hd.2⟩

private theorem interior_log_mono {R D d : ℝ} (hd : 0 < d) (hdR : d ≤ R) (hRD : R ≤ D) :
    1 ≤ 1 + Real.log (R / d) ∧ 1 + Real.log (R / d) ≤ 1 + Real.log (D / d) :=
  ⟨le_add_of_nonneg_right (Real.log_nonneg ((one_le_div hd).mpr hdR)),
    add_le_add_right (Real.log_le_log (div_pos (hd.trans_le hdR) hd)
      (div_le_div_of_nonneg_right hRD hd.le)) _⟩

/-- Localized logarithmic gradient bound from the Taylor estimate of Theorem 4.1. -/
theorem local_gradient_log_of_pointwise (hα : 0 < α) (hm : 0 < m)
    (hpt : ∃ C : ℝ, 0 < C ∧
      ∀ F : Sym n → ℝ, in_family l L F →
      ∀ (x₀ : Point n) (R : ℝ), 0 < R → ∀ u f : Point n → ℝ,
        ContinuousOn u (closedBall x₀ R) →
        MemLp f (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) →
        lp_solution p F (ball x₀ R) u f →
        ∃ b : Point n, HasGradientAt u b x₀ ∧
          affineError u x₀ b x₀ = 0 ∧
          ∀ x ∈ ball x₀ R, x ≠ x₀ →
            let d := dist x x₀
            let θ := excess (ball x₀ R) u / ENNReal.ofReal (R ^ (1 + α)) +
              ENNReal.ofReal (R ^ (1 - (n : ℝ) / p - α)) *
              eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball x₀ R))
            ENNReal.ofReal (affineError u x₀ b x) ≤
              ENNReal.ofReal (C * d ^ (1 + α) * (1 + Real.log (R / d)) ^ m) * θ) :
    ∃ C : ℝ → ℝ, (∀ t : ℝ, 0 < t → 0 < C t) ∧
      ∀ F : Sym n → ℝ, in_family l L F →
      ∀ U : Set (Point n), IsOpen U → ∀ u f : Point n → ℝ,
        MemLp f (ENNReal.ofReal p) (volume.restrict U) → lp_solution p F U u f →
        (∀ y ∈ U, DifferentiableAt ℝ u y) ∧
        ∀ K : Set (Point n), inside K U →
          let ρ := interiorRadius K U
          let D := Metric.diam K + 2 * ρ
          let W := ⋃ y ∈ K, ball y (2 * ρ)
          eLpNorm u ⊤ (volume.restrict W) < ⊤ ∧
          eLpNorm f (ENNReal.ofReal p) (volume.restrict W) < ⊤ ∧
          ∀ x ∈ K, ∀ z ∈ K, x ≠ z →
            let d := dist x z
            edist (gradient u x) (gradient u z) ≤
              ENNReal.ofReal (C ρ⁻¹ * d ^ α * (1 + Real.log (D / d)) ^ m) *
                (eLpNorm u ⊤ (volume.restrict W) +
                  eLpNorm f (ENNReal.ofReal p) (volume.restrict W)) := by
  apply local_gradient_of_pointwise (P := fun R d => (1 + Real.log (R / d)) ^ m)
    (σ := 1 - (n : ℝ) / p - α)
  · intro R D d hd hdR hRD
    obtain ⟨hlow, hmono⟩ := interior_log_mono hd hdR hRD
    exact ⟨Real.one_le_rpow hlow hm.le,
      Real.rpow_le_rpow (zero_le_one.trans hlow) hmono hm.le⟩
  · obtain ⟨E, hE, henv⟩ := exists_log_pow_envelope hα hm
    refine ⟨E, hE, ?_⟩
    intro D hD
    obtain ⟨w, _, hw, hcomp, _⟩ := henv D hD
    exact ⟨w, monotoneOn_of_modulus (hw _ le_rfl), hcomp⟩
  · exact hpt

/-- Corollary 4.5 for the same fixed exponent and parameters as Theorem 4.1. -/
theorem interior_gradient_log_of_pointwise (hα : 0 < α) (hm : 0 < m)
    (hpt : ∃ C : ℝ, 0 < C ∧
      ∀ F : Sym n → ℝ, in_family l L F →
      ∀ (x₀ : Point n) (R : ℝ), 0 < R → ∀ u f : Point n → ℝ,
        ContinuousOn u (closedBall x₀ R) →
        MemLp f (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) →
        lp_solution p F (ball x₀ R) u f →
        ∃ b : Point n, HasGradientAt u b x₀ ∧
          affineError u x₀ b x₀ = 0 ∧
          ∀ x ∈ ball x₀ R, x ≠ x₀ →
            let d := dist x x₀
            let θ := excess (ball x₀ R) u / ENNReal.ofReal (R ^ (1 + α)) +
              ENNReal.ofReal (R ^ (1 - (n : ℝ) / p - α)) *
              eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball x₀ R))
            ENNReal.ofReal (affineError u x₀ b x) ≤
              ENNReal.ofReal (C * d ^ (1 + α) * (1 + Real.log (R / d)) ^ m) * θ) :
    ∃ C : ℝ → ℝ, (∀ t : ℝ, 0 < t → 0 < C t) ∧
      ∀ F : Sym n → ℝ, in_family l L F →
      ∀ U : Set (Point n), IsOpen U → ∀ u f : Point n → ℝ,
        MemLp f (ENNReal.ofReal p) (volume.restrict U) → lp_solution p F U u f →
        (∀ y ∈ U, DifferentiableAt ℝ u y) ∧
        ∀ K : Set (Point n), inside K U →
          let ρ := interiorRadius K U
          let D := Metric.diam K + 2 * ρ
          ∀ x ∈ K, ∀ z ∈ K, x ≠ z →
            let d := dist x z
            edist (gradient u x) (gradient u z) ≤
              ENNReal.ofReal (C ρ⁻¹ * d ^ α * (1 + Real.log (D / d)) ^ m) *
                (eLpNorm u ⊤ (volume.restrict U) +
                  eLpNorm f (ENNReal.ofReal p) (volume.restrict U)) := by
  obtain ⟨C, hC, hlocal⟩ := local_gradient_log_of_pointwise hα hm hpt
  refine ⟨C, hC, ?_⟩
  intro F hF U hU u f hf hu
  obtain ⟨hd, hle⟩ := hlocal F hF U hU u f hf hu
  refine ⟨hd, ?_⟩
  intro K hK ρ D x hx z hz hne d
  have hμ := Measure.restrict_mono_set volume
    (subset_closure.trans (inside_interior_balls hU hK).2)
  exact ((hle K hK).2.2 x hx z hz hne).trans (mul_le_mul_right
    (add_le_add (eLpNorm_mono_measure u hμ) (eLpNorm_mono_measure f hμ)) _)

/-- Localized critical gradient bound from the Taylor estimate of Theorem 5.1. -/
theorem local_gradient_critical_of_pointwise (hα : 0 < α) (hA : 0 < A)
    (hpt : ∃ C : ℝ, 0 < C ∧
      ∀ F : Sym n → ℝ, in_family l L F →
      ∀ (x₀ : Point n) (R : ℝ), 0 < R → ∀ u f : Point n → ℝ,
        ContinuousOn u (closedBall x₀ R) →
        MemLp f (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) →
        lp_solution p F (ball x₀ R) u f →
        ∃ b : Point n, HasGradientAt u b x₀ ∧
          affineError u x₀ b x₀ = 0 ∧
          ∀ x ∈ ball x₀ R, x ≠ x₀ →
            let d := dist x x₀
            let θ := excess (ball x₀ R) u / ENNReal.ofReal (R ^ (1 + α)) +
              eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball x₀ R))
            ENNReal.ofReal (affineError u x₀ b x) ≤
              ENNReal.ofReal (C * d ^ (1 + α) * Real.exp (A * Real.sqrt (1 + Real.log (R / d)))) * θ) :
    ∃ C : ℝ → ℝ, (∀ t : ℝ, 0 < t → 0 < C t) ∧
      ∀ F : Sym n → ℝ, in_family l L F →
      ∀ U : Set (Point n), IsOpen U → ∀ u f : Point n → ℝ,
        MemLp f (ENNReal.ofReal p) (volume.restrict U) → lp_solution p F U u f →
        (∀ y ∈ U, DifferentiableAt ℝ u y) ∧
        ∀ K : Set (Point n), inside K U →
          let ρ := interiorRadius K U
          let D := Metric.diam K + 2 * ρ
          let W := ⋃ y ∈ K, ball y (2 * ρ)
          eLpNorm u ⊤ (volume.restrict W) < ⊤ ∧
          eLpNorm f (ENNReal.ofReal p) (volume.restrict W) < ⊤ ∧
          ∀ x ∈ K, ∀ z ∈ K, x ≠ z →
            let d := dist x z
            edist (gradient u x) (gradient u z) ≤
              ENNReal.ofReal (C ρ⁻¹ * d ^ α * Real.exp (A * Real.sqrt (1 + Real.log (D / d)))) *
                (eLpNorm u ⊤ (volume.restrict W) +
                  eLpNorm f (ENNReal.ofReal p) (volume.restrict W)) := by
  apply local_gradient_of_pointwise (P := fun R d => Real.exp (A * Real.sqrt (1 + Real.log (R / d))))
    (σ := 0)
  · intro R D d hd hdR hRD
    have hmono := (interior_log_mono hd hdR hRD).2
    exact ⟨Real.one_le_exp (mul_nonneg hA.le (Real.sqrt_nonneg _)),
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmono) hA.le)⟩
  · obtain ⟨E, hE, henv⟩ := exists_exp_sqrt_envelope hα hA
    refine ⟨E, hE, ?_⟩
    intro D hD
    obtain ⟨w, _, hw, hcomp, _⟩ := henv D hD
    exact ⟨w, monotoneOn_of_modulus (hw _ le_rfl), hcomp⟩
  · simpa only [Real.rpow_zero, ENNReal.ofReal_one, one_mul] using hpt

/-- Corollary 5.3 for the same fixed exponent and parameters as Theorem 5.1. -/
theorem interior_gradient_critical_of_pointwise (hα : 0 < α) (hA : 0 < A)
    (hpt : ∃ C : ℝ, 0 < C ∧
      ∀ F : Sym n → ℝ, in_family l L F →
      ∀ (x₀ : Point n) (R : ℝ), 0 < R → ∀ u f : Point n → ℝ,
        ContinuousOn u (closedBall x₀ R) →
        MemLp f (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) →
        lp_solution p F (ball x₀ R) u f →
        ∃ b : Point n, HasGradientAt u b x₀ ∧
          affineError u x₀ b x₀ = 0 ∧
          ∀ x ∈ ball x₀ R, x ≠ x₀ →
            let d := dist x x₀
            let θ := excess (ball x₀ R) u / ENNReal.ofReal (R ^ (1 + α)) +
              eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball x₀ R))
            ENNReal.ofReal (affineError u x₀ b x) ≤
              ENNReal.ofReal (C * d ^ (1 + α) * Real.exp (A * Real.sqrt (1 + Real.log (R / d)))) * θ) :
    ∃ C : ℝ → ℝ, (∀ t : ℝ, 0 < t → 0 < C t) ∧
      ∀ F : Sym n → ℝ, in_family l L F →
      ∀ U : Set (Point n), IsOpen U → ∀ u f : Point n → ℝ,
        MemLp f (ENNReal.ofReal p) (volume.restrict U) → lp_solution p F U u f →
        (∀ y ∈ U, DifferentiableAt ℝ u y) ∧
        ∀ K : Set (Point n), inside K U →
          let ρ := interiorRadius K U
          let D := Metric.diam K + 2 * ρ
          ∀ x ∈ K, ∀ z ∈ K, x ≠ z →
            let d := dist x z
            edist (gradient u x) (gradient u z) ≤
              ENNReal.ofReal (C ρ⁻¹ * d ^ α * Real.exp (A * Real.sqrt (1 + Real.log (D / d)))) *
                (eLpNorm u ⊤ (volume.restrict U) +
                  eLpNorm f (ENNReal.ofReal p) (volume.restrict U)) := by
  obtain ⟨C, hC, hlocal⟩ := local_gradient_critical_of_pointwise hα hA hpt
  refine ⟨C, hC, ?_⟩
  intro F hF U hU u f hf hu
  obtain ⟨hd, hle⟩ := hlocal F hF U hU u f hf hu
  refine ⟨hd, ?_⟩
  intro K hK ρ D x hx z hz hne d
  have hμ := Measure.restrict_mono_set volume
    (subset_closure.trans (inside_interior_balls hU hK).2)
  exact ((hle K hK).2.2 x hx z hz hne).trans (mul_le_mul_right
    (add_le_add (eLpNorm_mono_measure u hμ) (eLpNorm_mono_measure f hμ)) _)

end EndpointFN.Endpoint

end
