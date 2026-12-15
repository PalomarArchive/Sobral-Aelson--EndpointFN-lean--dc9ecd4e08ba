module

public import EndpointFN.Foundation.MaximalSeries
public import EndpointFN.Foundation.WeightedLevels
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Lᵖ control of a simultaneous good scale

The recurrence estimates the cost of analytic exceptional sets. The
maximal inequality controls the additional source exceptional sets.
Combining the two chooses a common scale at almost every point.
-/

public section

open Set Filter MeasureTheory Metric
open scoped ENNReal

namespace EndpointFN.Foundation

variable {n : ℕ} {p q A M ε δ : ℝ}

private theorem weighted_exceptional_union (hA : 1 < A) (hM : 0 < M)
    {S T : ℕ → Set (Point n)}
    (hs : Summable (fun k => (A ^ k * M) ^ p * volume.real (S k)))
    (ht : Summable (fun k => (A ^ k * M) ^ p * volume.real (T k))) :
    Summable (fun k => (A ^ (k + 1) * M) ^ p * volume.real (S k ∪ T k)) ∧
    tsum (fun k => (A ^ (k + 1) * M) ^ p * volume.real (S k ∪ T k)) ≤
      A ^ p * (tsum (fun k => (A ^ k * M) ^ p * volume.real (S k)) +
        tsum (fun k => (A ^ k * M) ^ p * volume.real (T k))) := by
  have hA0 := zero_lt_one.trans hA
  have hcost (k : ℕ) : (A ^ (k + 1) * M) ^ p * volume.real (S k ∪ T k) ≤
      A ^ p * ((A ^ k * M) ^ p * volume.real (S k) + (A ^ k * M) ^ p * volume.real (T k)) := by
    rw [pow_succ', mul_assoc, Real.mul_rpow hA0.le (by positivity), mul_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (measureReal_union_le _ _) (by positivity)) (by positivity)
  have h := (hs.add ht).mul_left (A ^ p)
  have hu := h.of_nonneg_of_le
    (fun _ => mul_nonneg (by positivity) measureReal_nonneg) hcost
  refine ⟨hu, (hu.tsum_le_tsum hcost h).trans_eq ?_⟩
  rw [tsum_mul_left, hs.tsum_add ht]

/-- A real integral computes the extended norm when the power is integrable. -/
theorem eLpNorm_of_nonneg_rpow_integrable {μ : Measure (Point n)} {g : Point n → ℝ}
    (hp : 0 < p) (hm : AEStronglyMeasurable g μ) (hg : ∀ x, 0 ≤ g x)
    (hi : Integrable (fun x => g x ^ p) μ) :
    eLpNorm g (ENNReal.ofReal p) μ = ENNReal.ofReal ((∫ x, g x ^ p ∂μ) ^ p⁻¹) := by
  have hn (x) : 0 ≤ g x ^ p := Real.rpow_nonneg (hg x) _
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hm, ENNReal.toReal_ofReal hp.le, one_div,
    ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg hn) (inv_pos.mpr hp).le,
    ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn)]
  congr 1
  exact lintegral_congr fun x => by
    rw [Real.enorm_of_nonneg (hg x), ENNReal.ofReal_rpow_of_nonneg (hg x) hp.le]

private theorem good_scale_cost {V D I b u a h : ℝ} (hp : 0 < p) (hM : 0 < M)
    (hA : 0 < A) (hD : 0 < D) (hV : 0 ≤ V) (hI : 0 ≤ I)
    (hb : b ≤ V) (hu : u ≤ V) (hh : h ≤ D * I)
    (ha : a ≤ 2 * (M ^ p * b + A ^ p * h)) :
    M ^ p * u + A ^ p * (a + h) ≤
      (V + A ^ p * (2 * (V + A ^ p * D) + D)) * (M + I ^ p⁻¹) ^ p := by
  let X := (M + I ^ p⁻¹) ^ p
  have hA0 := Real.rpow_pos_of_pos hA p
  have hm0 := Real.rpow_pos_of_pos hM p
  have hI0 := Real.rpow_nonneg hI p⁻¹
  have hm : M ^ p ≤ X := Real.rpow_le_rpow hM.le (le_add_of_nonneg_right hI0) hp.le
  have hi : I ≤ X := (Real.rpow_inv_rpow hI hp.ne').symm.le.trans
    (Real.rpow_le_rpow hI0 (le_add_of_nonneg_left hM.le) hp.le)
  have hbound {w : ℝ} (hw : w ≤ V) : M ^ p * w ≤ X * V :=
    (mul_le_mul_of_nonneg_left hw hm0.le).trans (mul_le_mul_of_nonneg_right hm hV)
  have hhX := hh.trans (mul_le_mul_of_nonneg_left hi hD.le)
  have haX := ha.trans (mul_le_mul_of_nonneg_left (add_le_add (hbound hb)
    (mul_le_mul_of_nonneg_left hhX hA0.le)) (by norm_num))
  refine (add_le_add (hbound hu)
    (mul_le_mul_of_nonneg_left (add_le_add haX hhX) hA0.le)).trans_eq ?_
  dsimp only [X]
  ring

/-- Every point outside a null set admits a good scale controlled by a
measurable Lᵖ function. Neither exceptional family needs to be nested. -/
theorem exists_good_scale_bound (n : ℕ) (hq : 0 < q) (hpq : q < p) (hδ : 0 < δ)
    (hA : 1 < A) (hsmall : ε * A ^ p ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ f : Point n → ℝ, Continuous f →
      HasCompactSupport f → (∀ x, 0 ≤ f x) →
      ∀ U : Set (Point n), U ⊆ ball 0 1 → ∀ bad : ℕ → Set (Point n),
      (∀ k, MeasurableSet (bad k)) → (∀ k, bad k ⊆ U) →
      (∀ k, volume.real (bad (k + 1)) ≤ ε * volume.real (bad k) +
        volume.real (high_average (fun x => f x ^ q) ((δ * (A ^ k * M)) ^ q))) →
      ∃ F : Point n → ℝ, Measurable F ∧ (∀ x, 0 ≤ F x) ∧
        eLpNorm F (ENNReal.ofReal p) (volume.restrict U) ≤
          ENNReal.ofReal C * (ENNReal.ofReal M + eLpNorm f (ENNReal.ofReal p) volume) ∧
        ∀ᵐ x ∂volume.restrict U, M ≤ F x ∧ ∃ k : ℕ, x ∉ bad k ∧
          x ∉ high_average (fun y => f y ^ q) ((δ * (A ^ k * M)) ^ q) ∧
          A ^ k * M ≤ F x := by
  obtain ⟨D, hD, hmax⟩ := high_average_power_series n hq hpq hδ hA
  have hp := hq.trans hpq
  have hA0 := zero_lt_one.trans hA
  let V := volume.real (ball (0 : Point n) 1)
  have hV : 0 < V := positive_real_volume_ball 0 one_pos
  let W := V + A ^ p * (2 * (V + A ^ p * D) + D)
  have hW : 0 < W := by unfold W; positivity
  refine ⟨W ^ p⁻¹, Real.rpow_pos_of_pos hW _, ?_⟩
  intro M hM f hc hs hf U hU bad hm hb hr
  let T (k : ℕ) := high_average (fun x => f x ^ q) ((δ * (A ^ k * M)) ^ q)
  have hqI : Integrable (fun x => f x ^ q) :=
    (hc.rpow_const fun _ => Or.inr hq.le).integrable_of_hasCompactSupport
      (hs.rpow_const hq.ne')
  have hpI : Integrable (fun x => f x ^ p) :=
    (hc.rpow_const fun _ => Or.inr hp.le).integrable_of_hasCompactSupport
      (hs.rpow_const hp.ne')
  have ht (k : ℕ) : volume (T k) ≠ ∞ :=
    (high_average_bound hqI (fun x => Real.rpow_nonneg (hf x) _)
      (Real.rpow_pos_of_pos (mul_pos hδ (mul_pos (pow_pos hA0 k) hM)) q)).1
  have hUf : volume U < ∞ := (measure_mono hU).trans_lt measure_ball_lt_top
  have hbf (k : ℕ) : volume (bad k) < ∞ := (measure_mono (hb k)).trans_lt hUf
  obtain ⟨hhs, hhh⟩ := hmax M hM f hc hs hf
  obtain ⟨hbs, hbh⟩ := weighted_level_recurrence (β := fun k => volume.real (bad k))
    (γ := fun k => volume.real (T k)) hA hM (fun _ => measureReal_nonneg)
    (fun _ => measureReal_nonneg) hsmall hr hhs
  obtain ⟨he, hec⟩ := weighted_exceptional_union (S := bad) (T := T) hA hM hbs hhs
  obtain ⟨F, hFm, hFM, hFi, hFc, hFg⟩ := exists_scale_of_summable_levels
    (E := fun k => bad k ∪ T k) hA hM hp hUf.ne
    (fun k => (hm k).union (isOpen_high_average _ _).measurableSet)
    (fun k => (measure_union_lt_top (hbf k) (ht k).lt_top).ne) he
  have hF (x : Point n) : 0 ≤ F x := hM.le.trans (hFM x)
  refine ⟨F, hFm, hF, ?_, ?_⟩
  · let I := ∫ x, f x ^ p
    have hI : 0 ≤ I := integral_nonneg fun x => Real.rpow_nonneg (hf x) _
    have hI0 := Real.rpow_nonneg hI p⁻¹
    have hX : (∫ x in U, F x ^ p) ≤ W * (M + I ^ p⁻¹) ^ p :=
      (hFc.trans (add_le_add le_rfl hec)).trans (good_scale_cost hp hM hA0 hD hV.le hI
        (measureReal_mono ((hb 0).trans hU) measure_ball_lt_top.ne)
        (measureReal_mono hU measure_ball_lt_top.ne) hhh hbh)
    rw [eLpNorm_of_nonneg_rpow_integrable hp hFm.aestronglyMeasurable hF hFi,
      eLpNorm_of_nonneg_rpow_integrable hp hc.aestronglyMeasurable hf hpI,
      ← ENNReal.ofReal_add hM.le hI0,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hW.le _)]
    apply ENNReal.ofReal_le_ofReal
    refine (Real.rpow_le_rpow (integral_nonneg fun x => Real.rpow_nonneg (hF x) _)
      hX (inv_pos.mpr hp).le).trans_eq ?_
    rw [Real.mul_rpow hW.le (Real.rpow_nonneg (add_nonneg hM.le hI0) _),
      Real.rpow_rpow_inv (add_nonneg hM.le hI0) hp.ne']
  · filter_upwards [ae_restrict_of_ae hFg] with x hx
    obtain ⟨k, hk, hle⟩ := hx
    exact ⟨hFM x, k, fun h => hk (Or.inl h), fun h => hk (Or.inr h), hle⟩

end EndpointFN.Foundation

end
