module

public import EndpointFN.Foundation.SourceCover
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! # Local Lⁿ bounds on a finite cover of a high level set -/

public section

open MeasureTheory Set Filter Metric
open scoped NNReal

namespace EndpointFN.Foundation

variable {n : ℕ} {s t : ℝ} {f : Point n → ℝ}

theorem integral_pow_of_nonneg (hn : 0 < n) (hc : Continuous f)
    (hf : ∀ y, 0 ≤ f y) (μ : Measure (Point n)) :
    (∫ y, f y ^ n ∂μ) = (eLpNorm f n μ).toReal ^ n := by
  have hnorm := eLpNorm_nnreal_pow_eq_lintegral (p := (n : ℝ≥0))
    (Nat.cast_ne_zero.mpr hn.ne') (hc.aestronglyMeasurable (μ := μ))
  simp only [ENNReal.coe_natCast, NNReal.coe_natCast, ENNReal.rpow_natCast] at hnorm
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun y => pow_nonneg (hf y) n)
    (hc.pow n).aestronglyMeasurable, ← ENNReal.toReal_pow, hnorm]
  congr 1
  exact lintegral_congr fun y => by rw [Real.enorm_of_nonneg (hf y),ENNReal.ofReal_pow (hf y)]

theorem compact_level_set_of_pos (hc : Continuous f) (hk : HasCompactSupport f)
    (ht : 0 < t) : IsCompact {y | t ≤ f y} :=
  hk.isCompact.of_isClosed_subset (isClosed_le continuous_const hc)
    (fun _ hy => subset_tsupport f (ne_of_gt (ht.trans_le hy)))

private theorem source_average_at_scale (hn : 0 < n)
    (hc : Continuous f) (hf : ∀ y, 0 ≤ f y) (ht : 0 < t)
    {x : Point n} {r : ℝ} (hr : 0 < r)
    (hout : ¬ ball x (101*r) ⊆ high_average (fun y => f y ^ n) (t^n)) :
    (eLpNorm f n (volume.restrict (ball x (10*r)))).toReal ≤
      (101*(1+volume.real (ball (0 : Point n) 1))*t)*r := by
  have hB : (∫ y in ball x (101*r), f y ^ n) ≤ t^n * volume.real (ball x (101*r)) :=
    le_of_not_gt fun h => hout (ball_subset_high_average (by positivity) h)
  have hV := positive_real_volume_ball (0 : Point n) one_pos
  have hV' : volume.real (ball (0 : Point n) 1) ≤ (1 + volume.real (ball (0 : Point n) 1))^n :=
    le_trans (by linarith : volume.real (ball (0 : Point n) 1) ≤
      1+volume.real (ball (0 : Point n) 1)) (le_self_pow₀ (by linarith) hn.ne')
  rw [real_volume_ball _ (show 0 < 101*r by positivity)] at hB
  apply (pow_le_pow_iff_left₀ ENNReal.toReal_nonneg (by positivity) hn.ne').mp
  rw [← integral_pow_of_nonneg hn hc hf]
  have hi : IntegrableOn (fun y => f y ^ n) (ball x (101*r)) :=
    ((hc.pow n).continuousOn.integrableOn_compact (isCompact_closedBall x (101*r))).mono_set
      ball_subset_closedBall
  refine (setIntegral_mono_set hi (Eventually.of_forall fun y => pow_nonneg (hf y) _)
    (Eventually.of_forall (ball_subset_ball (by linarith : 10*r ≤ 101*r)))).trans
      (hB.trans ?_)
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV'
    (show 0 ≤ (101*r)^n by positivity)) (pow_nonneg ht.le n)) ?_
  simp only [mul_pow]
  exact le_of_eq (by ring)

/-- The selected balls have bounded multiplicity even after expansion.
The final inequality controls the measure of the whole expanded cover. -/
theorem exists_source_cover (hn : 0 < n) (hc : Continuous f) (hk : HasCompactSupport f)
    (hf : ∀ y, 0 ≤ f y) (ht : 0 < t) (hs : 0 < s)
    (hi : (∫ y, f y ^ n) ≤ (t*s)^n * volume.real (ball (0 : Point n) 1)) :
    ∃ (I : Finset (Point n)) (r : Point n → ℝ),
      (↑I : Set (Point n)) ⊆ tsupport f ∧
      {y | 2*t ≤ f y} ⊆ ⋃ i ∈ I, ball i (7/2 * r i) ∧
      (∀ x ∈ I, 0 < r x ∧ 15*r x ≤ s ∧
        (eLpNorm f n (volume.restrict (ball x (10*r x)))).toReal ≤
          (101*(1+volume.real (ball (0 : Point n) 1))*t)*r x) ∧
      (∀ y, (∑ x ∈ I, (closedBall x (15*r x)).indicator (fun _ => (1 : ℝ)) y) ≤ 64 ^ n) ∧
      volume.real (⋃ i ∈ I, closedBall i (15*r i)) ≤
        (4*s)^n * volume.real (ball (0 : Point n) 1) := by
  have hpow : Integrable (fun y => f y ^ n) :=
    (hc.pow n).integrable_of_hasCompactSupport
      (hk.comp_left (g := fun a => a^n) (zero_pow hn.ne'))
  let Z := high_average (fun y => f y ^ n) (t^n)
  have hz (K) (hsK : K ⊆ Z) (hK : IsCompact K) :
      volume.real K ≤ (4*s)^n * volume.real (ball (0 : Point n) 1) := by
    apply le_of_mul_le_mul_left _ (pow_pos ht n)
    refine (compact_high_average_bound hpow (fun y => pow_nonneg (hf y) _) (pow_pos ht n)
      hK hsK).trans ((mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (4:ℝ)^n)).trans ?_)
    rw [mul_pow,mul_pow]
    exact le_of_eq (by ring)
  have hlev : {y | 2*t ≤ f y} ⊆ Z := fun x hx =>
    mem_high_average_of_lt (hc.pow n).continuousAt hpow
      (pow_lt_pow_left₀ ((show t < 2*t by linarith).trans_le hx) ht.le hn.ne')
  obtain ⟨I,r,hI,hc',hr,ho⟩ := exists_dist_cover hn hs (isOpen_high_average _ _) hz
    (compact_level_set_of_pos hc hk (by positivity)) hlev
  refine ⟨I,r,fun x hx => subset_tsupport f (ne_of_gt ((show 0 < 2*t by positivity).trans_le
    (hI hx))),hc',?_,ho,?_⟩
  · intro x hx
    obtain ⟨hp,hle,_,hout⟩ := hr x hx
    exact ⟨hp,hle,source_average_at_scale hn hc hf ht hp hout⟩
  · exact hz _ (iUnion₂_subset fun i him => (hr i him).2.2.1)
      (I.finite_toSet.isCompact_biUnion fun i _ => isCompact_closedBall _ _)

end EndpointFN.Foundation
end
