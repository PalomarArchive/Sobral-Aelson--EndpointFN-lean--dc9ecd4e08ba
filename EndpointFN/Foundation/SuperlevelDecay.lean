/-
Copyright (c) 2026 PDEAtlas Team. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: PDEAtlas Team

Adapted from PDEAtlas revision 5300436219a68f880bcf0f57e45d7e4ad179e660.
namespace and explicit section parameters only; pinned Lean4.35 Mathlib API.

EndpointFN adaptation. See NOTICE.md for provenance.
Starts the iteration at an arbitrary positive threshold instead of one.
-/

module

public import EndpointFN.Foundation.SubboxMeasureGrowth
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Geometric decay of continuous superlevels

A uniform dense-child implication, together with one initial density bound,
gives geometric decay at the levels `Mᵏ τ`. The induction uses the separation of
distinct continuous superlevels and Mathlib's subbox partition theorem.
-/

public section
noncomputable section

namespace EndpointFN.Foundation

open BoxIntegral BoxIntegral.Prepartition MeasureTheory Set


/-- Iteration of the dense-child implication gives geometric level-set decay. -/
theorem measure_superlevel_pow_le
    {ι : Type*} [Fintype ι]
    (μ : Measure (ι → ℝ)) [IsLocallyFiniteMeasure μ]
    (I : Box ι) {u : (ι → ℝ) → ℝ} (hu : ContinuousOn u I.Icc)
    {M δ τ : ℝ} (hM : 1 < M) (hδ : 0 ≤ δ) (hτ : 0 < τ)
    (P : Box ι → Prop) (hPI : P I)
    (hPsplit : ∀ J ≤ I, P J → ∀ Q ∈ splitCenter J, P Q)
    (hparent : ∀ t : ℝ, τ ≤ t → ∀ J ≤ I, P J → ∀ Q ∈ splitCenter J,
      δ * μ.real Q < (μ.restrict {x | M * t < u x}).real Q →
        (J : Set (ι → ℝ)) ⊆ {x | t < u x})
    (hinitial : (μ.restrict {x | M * τ < u x}).real I ≤ δ * μ.real I) :
    ∀ k : ℕ, (μ.restrict {x | M ^ k * τ < u x}).real I ≤ δ ^ k * μ.real I := by
  have hmono {s t : ℝ} (hst : s ≤ t) :
      (μ.restrict {x | t < u x}).real I ≤ (μ.restrict {x | s < u x}).real I := by
    rw [measureReal_restrict_apply I.measurableSet_coe,
      measureReal_restrict_apply I.measurableSet_coe]
    exact measureReal_mono (inter_subset_inter_right _ (fun _ hx ↦ hst.trans_lt hx))
      (measure_mono inter_subset_left |>.trans_lt (I.measure_coe_lt_top μ)).ne
  intro k
  induction k with
  | zero =>
    simp only [pow_zero, one_mul]
    rw [measureReal_restrict_apply I.measurableSet_coe]
    exact measureReal_mono inter_subset_left (I.measure_coe_lt_top μ).ne
  | succ k ih =>
    have hsmall : (μ.restrict {x | M ^ (k + 1) * τ < u x}).real I ≤ δ * μ.real I :=
      (hmono (mul_le_mul_of_nonneg_right
        (le_self_pow₀ hM.le (Nat.succ_ne_zero k)) hτ.le)).trans hinitial
    have hgrowth := measure_restrict_le_mul_of_subbox_parent μ I hδ P hPI hPsplit
      (fun J hJI hPJ Q hQ hdense ↦
        hparent (M ^ k * τ) (le_mul_of_one_le_left hτ.le (one_le_pow₀ hM.le)) J hJI hPJ Q hQ
          (by simpa only [pow_succ', mul_assoc] using hdense))
      (superlevel_subbox_separation I hu
        (mul_lt_mul_of_pos_right (pow_lt_pow_right₀ hM (Nat.lt_succ_self k)) hτ))
      hsmall
    calc
      (μ.restrict {x | M ^ (k + 1) * τ < u x}).real I ≤
          δ * (μ.restrict {x | M ^ k * τ < u x}).real I := hgrowth
      _ ≤ δ * (δ ^ k * μ.real I) := mul_le_mul_of_nonneg_left ih hδ
      _ = δ ^ (k + 1) * μ.real I := by rw [pow_succ', mul_assoc]

end EndpointFN.Foundation
end
end
