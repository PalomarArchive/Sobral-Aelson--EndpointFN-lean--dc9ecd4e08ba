module

public import EndpointFN.Frozen.LocalLp
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! # Change of measure for rescaled Sobolev tests

A test on the unit ball is transported to the original ball by composing
with the inverse similarity. The same change of variables preserves local
integrability, local Lᵖ membership, and the almost-everywhere test inequalities.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace EndpointFN.Endpoint

variable {n : ℕ} {r p : ℝ} {V : Set (Point n)} {v : Point n → ℝ}

/-- The similarity from unit coordinates to the original coordinates. -/
@[expose] noncomputable def testSimilarity (x : Point n) (hr : 0 < r) : Point n ≃ₜ Point n where
  toFun y := x + r • y
  invFun y := r⁻¹ • (y-x)
  left_inv y := by simp only [add_sub_cancel_left, inv_smul_smul₀ hr.ne']
  right_inv y := by simp only [smul_inv_smul₀ hr.ne', add_sub_cancel]
  continuous_toFun := continuous_const.add (continuous_id.const_smul r)
  continuous_invFun := (continuous_id.sub continuous_const).const_smul r⁻¹

/-- Pushforward of restricted volume by the inverse similarity. -/
theorem testSimilarity_map_restrict (x : Point n) (hr : 0 < r) (V : Set (Point n)) :
    let S := (testSimilarity x hr).symm
    Measure.map S (volume.restrict (S ⁻¹' V)) =
      ENNReal.ofReal (r^n) • volume.restrict V := by
  intro S
  rw [← S.measurableEmbedding.restrict_map, ← Measure.restrict_smul]
  congr 1
  let D := fun z : Point n => r⁻¹ • z
  let B := fun z : Point n => z-x
  have hd : Measurable D := (continuous_id.const_smul r⁻¹).measurable
  have hb : Measurable B := (continuous_id.sub continuous_const).measurable
  change Measure.map (D ∘ B) volume = _
  rw [← Measure.map_map hd hb]
  unfold B D
  rw [map_sub_right_eq_self, Measure.map_addHaar_smul _ (inv_ne_zero hr.ne'),
    finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hr _)]

/-- Almost-everywhere transfer on the whole testing set. -/
theorem testSimilarity_ae (x : Point n) (hr : 0 < r) {P : Point n → Prop}
    (h : ∀ᵐ y ∂volume.restrict V, P y) :
    let S := (testSimilarity x hr).symm
    ∀ᵐ z ∂volume.restrict (S ⁻¹' V), P (S z) := by
  intro S
  apply ae_of_ae_map S.continuous.measurable.aemeasurable
  rw [testSimilarity_map_restrict x hr V]
  exact Measure.ae_smul_measure h _

theorem testSimilarity_integral (x : Point n) (hr : 0 < r) (V : Set (Point n))
    (v : Point n → ℝ) :
    let S := (testSimilarity x hr).symm
    (∫ z in S ⁻¹' V, v (S z)) = r^n * ∫ y in V, v y := by
  intro S
  rw [← S.measurableEmbedding.integral_map, testSimilarity_map_restrict x hr V,
    integral_smul_measure, ENNReal.toReal_ofReal (pow_pos hr n).le, smul_eq_mul]

private theorem testSimilarity_map_compact (x : Point n) (hr : 0 < r) (K : Set (Point n)) :
    let S := (testSimilarity x hr).symm
    Measure.map S (volume.restrict K) =
      ENNReal.ofReal (r^n) • volume.restrict (Set.image S K) := by
  intro S
  have h := testSimilarity_map_restrict x hr (Set.image S K)
  dsimp only at h
  rwa [Set.preimage_image_eq _ S.injective] at h

theorem testSimilarity_local_lp (x : Point n) (hr : 0 < r) (c : ℝ) (hv : local_lp p V v) :
    let S := (testSimilarity x hr).symm
    local_lp p (S ⁻¹' V) (fun z => c * v (S z)) := by
  intro S
  refine ⟨hv.1, hv.2.1.preimage S.continuous, ?_⟩
  intro K hK hKV
  have hm : MemLp v (ENNReal.ofReal p) (Measure.map S (volume.restrict K)) := by
    rw [testSimilarity_map_compact x hr K]
    exact (hv.2.2 _ (hK.image S.continuous) (image_subset_iff.mpr hKV)).smul_measure
      ENNReal.ofReal_ne_top
  exact (hm.comp_of_map S.continuous.measurable.aemeasurable).const_mul c

theorem testSimilarity_locallyIntegrableOn (x : Point n) (hr : 0 < r) (c : ℝ)
    (hV : IsOpen V) (hv : LocallyIntegrableOn v V volume) :
    let S := (testSimilarity x hr).symm
    LocallyIntegrableOn (fun z => c * v (S z)) (S ⁻¹' V) volume := by
  intro S
  apply (locallyIntegrableOn_iff (hV.preimage S.continuous).isLocallyClosed).mpr
  intro K hKV hK
  have hm : Integrable v (Measure.map S (volume.restrict K)) := by
    rw [testSimilarity_map_compact x hr K]
    exact (hv.integrableOn_compact_subset (image_subset_iff.mpr hKV)
      (hK.image S.continuous)).smul_measure ENNReal.ofReal_ne_top
  exact (hm.comp_measurable S.continuous.measurable).const_mul c

end EndpointFN.Endpoint

end
