module

public import EndpointFN.Analysis.GradientGlobal

/-!
# Lemma 4.4

The small and large distance bounds share the constant 8. The final local
implication uses singleton sets for differentiability and the given sets
for the gradient seminorm.
-/

public section
noncomputable section

open MeasureTheory Set Metric
open scoped Topology ENNReal RealInnerProductSpace

namespace EndpointFN.Analysis

/-- Lemma 4.4. The same slopes give differentiability and both bounds, with a local consequence. -/
theorem gradient_of_expansions :
    ∀ n : ℕ, 2 ≤ n → ∃ C : ℝ, 0 < C ∧
    ∀ U : Set (Point n), IsOpen U → ∀ (w : ℝ → ℝ) (hw : is_modulus (ediam U) w),
    ∀ u : Point n → ℝ, MemLp u ⊤ (volume.restrict U) →
      (∀ (K : Set (Point n)) (hK : inside K U) (R : ℝ), 0 < R →
        (∀ y ∈ K, ball y R ⊆ U) →
        ∀ M : ℝ, 0 ≤ M → ∀ b : Point n → Point n,
          (∀ y ∈ K, expands_at u w R M y (b y)) →
          (∀ y ∈ K, HasGradientAt u (b y) y) ∧
          (∀ x ∈ K, ∀ z ∈ K, 0 < dist x z → dist x z < R / 4 →
            ‖gradient u x - gradient u z‖ ≤ C * M * w (dist x z)) ∧
          ContinuousOn (gradient u) K ∧
          (let N := modulusSeminorm K (gradient u) hw (ediam_mono (subset_closure.trans hK.2))
           N < ⊤ ∧ (K = ∅ → N = 0) ∧ (K.Nonempty →
             N ≤ ENNReal.ofReal (C * M) + ENNReal.ofReal (C / w (R / 4)) *
               (eLpNorm u ⊤ (volume.restrict U) / ENNReal.ofReal R +
                 ENNReal.ofReal (M * w R))))) ∧
      ((∀ K : Set (Point n), inside K U →
          ∃ R M : ℝ, 0 < R ∧ 0 ≤ M ∧
            (∀ y ∈ K, ball y R ⊆ U) ∧
            ∀ y ∈ K, ∃ b : Point n, expands_at u w R M y b) →
        c1_mod_loc U u hw) := by
  intro n hn
  refine ⟨8, by positivity, ?_⟩
  intro U _hU w hw u hu
  constructor
  · intro K hK R hR hball M hM b h
    obtain ⟨hg, hsmall, hc⟩ := gradient_local_of_expansions hn hw hR hball h
    have hD := ediam_mono (subset_closure.trans hK.2)
    have hN := modulusSeminorm_gradient_bound hn hw hu hD hR hball hM
      (fun y hy ↦ ⟨b y, h y hy⟩)
    refine ⟨hg, hsmall, hc, hN.1, ?_, fun _ ↦ hN.2⟩
    rintro rfl
    exact modulusSeminorm_empty _ _ _
  · intro h
    constructor
    · intro x hx
      have hxs : inside {x} U := by
        rw [inside, closure_singleton]
        exact ⟨isCompact_singleton, singleton_subset_iff.mpr hx⟩
      obtain ⟨R, M, hR, _, hball, hexp⟩ := h {x} hxs
      obtain ⟨p, hp⟩ := hexp x (mem_singleton x)
      have hD := ofReal_radius_le_ediam hn hR (hball x (mem_singleton x))
      exact (hasGradientAt_of_expands_at hw hD hR hp).differentiableAt
    · intro K hK
      obtain ⟨R, M, hR, hM, hball, hexp⟩ := h K hK
      have hD := ediam_mono (subset_closure.trans hK.2)
      exact (modulusSeminorm_gradient_bound hn hw hu hD hR hball hM hexp).1

end EndpointFN.Analysis
end
end
