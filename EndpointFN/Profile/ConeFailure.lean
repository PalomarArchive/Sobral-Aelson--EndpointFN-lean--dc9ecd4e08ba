module

public import EndpointFN.Profile.ConeLevels
public import EndpointFN.Profile.ProfileCompact
import EndpointFN.Foundation.MaximalCover
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Failure of strong and weak membership in Proposition 7.1

At the threshold, integrals on shrinking balls would have to tend to zero
if the strong norm were finite. Above the threshold, the same balls force
the distribution mass to tend to infinity. Both failures are witnessed on
the fixed compact ball of radius one half.
-/

public section

open MeasureTheory Set Metric Filter
open scoped Topology ENNReal

namespace EndpointFN.Profile

open EndpointFN.Foundation

variable {n : ℕ} {α m p c δ ε q : ℝ} {e a : Point n} {g : Point n → ℝ}

private theorem small_profile_radii (hδ : 0 < δ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 (min δ (1 / 2)) :=
  Filter.Eventually.and self_mem_nhdsWithin
    ((eventually_lt_nhds (lt_min hδ (by norm_num : (0 : ℝ) < 1 / 2))).filter_mono
      nhdsWithin_le_nhds)

/-- The dilated balls have vanishing volume, also after restriction. -/
private theorem tendsto_cone_ball_measure (hn : 2 ≤ n) (a : Point n)
    (hq : 0 < q) (K : Set (Point n)) :
    Tendsto (fun r : ℝ => (volume.restrict K) (ball (r • a) (q * r)))
      (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun r : ℝ => volume (ball (r • a) (q * r))) (𝓝[>] 0) (𝓝 0) := by
    have hv : Tendsto (fun r : ℝ => (q * r) ^ n * volume.real (ball (0 : Point n) 1))
        (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ => (q * r) ^ n * volume.real (ball (0 : Point n) 1)) :=
        by fun_prop
      simpa only [mul_zero, zero_pow (by omega : n ≠ 0), zero_mul] using
        (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
    have ht := ENNReal.tendsto_ofReal hv
    rw [ENNReal.ofReal_zero] at ht
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [← real_volume_ball (r • a) (mul_pos hq hr), ofReal_measureReal measure_ball_lt_top.ne]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) (fun _ => Measure.restrict_le_self _)

/-- At m=1 any cone lower bound contradicts compact strong integrability. -/
theorem profile_cone_not_memLp (hn : 2 ≤ n) (ha1 : α < 1) (hp : 0 < p)
    (he : p * (1 - α) = (n : ℝ)) (he₀ : ‖e‖ = 1)
    (hc : 0 < c) (hδ : 0 < δ) (hε : 0 < ε)
    (hl : ∀ x ∈ ball 0 1 \ {0}, ‖x‖ < δ → dist (‖x‖⁻¹ • x) e < ε →
      c * ‖x‖ ^ (α - 1) ≤ |g x|) :
    ¬ MemLp g (ENNReal.ofReal p) (volume.restrict (closedBall 0 (1 / 2))) := by
  intro hmem
  obtain ⟨a, q, hq, hlevels⟩ := profile_cone_levels (g := g) (δ := δ)
    ha1 le_rfl he₀ hc hε (by simpa only [sub_self, Real.rpow_zero, mul_one] using hl)
  let K := closedBall (0 : Point n) (1 / 2)
  let S := fun r : ℝ => ball (r • a) (q * r)
  let B := c ^ p * q ^ n * volume.real (ball (0 : Point n) 1)
  have hB : 0 < B :=
    mul_pos (by positivity) (positive_real_volume_ball _ one_pos)
  have hint := hmem.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hp)
    ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at hint
  have hzero := hint.tendsto_setIntegral_nhds_zero (s := S)
    (tendsto_cone_ball_measure hn a hq K)
  obtain ⟨r, hr, hsmall⟩ :=
    ((small_profile_radii hδ).and (hzero.eventually (eventually_lt_nhds hB))).exists
  have hr1 := (hr.2.trans_le (min_le_right _ _)).trans (by norm_num : (1 : ℝ) / 2 < 1)
  have hs : S r ⊆ K := fun _ hx => (hlevels r hr hx).1
  rw [Measure.restrict_restrict_of_subset hs] at hsmall
  have hle (x) (hx : x ∈ S r) : (c * r ^ (α - 1)) ^ p ≤ ‖g x‖ ^ p := by
    rw [Real.norm_eq_abs]
    apply Real.rpow_le_rpow (mul_nonneg hc.le (Real.rpow_nonneg hr.1.le _)) _ hp.le
    simpa only [sub_self, Real.rpow_zero, mul_one] using (hlevels r hr hx).2.le
  have hi : IntegrableOn (fun x => ‖g x‖ ^ p) K := hint
  have hbound := setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
    (hi.mono_set hs) measurableSet_ball hle
  rw [setIntegral_const, smul_eq_mul, mul_comm] at hbound
  have heq : (c * r ^ (α - 1)) ^ p * volume.real (S r) = B := by
    simpa only [sub_self, zero_mul, Real.rpow_zero, mul_one] using
      profile_level_mass a he hc hq hr.1 hr1 1
  exact hsmall.not_ge (heq.ge.trans hbound)

/-- For m>1 the distribution function on the compact half-ball is unbounded
after multiplication by the critical power of the level. -/
theorem profile_cone_unbounded (ha1 : α < 1) (hm : 1 < m) (hp : 0 < p)
    (he : p * (1 - α) = (n : ℝ)) (he₀ : ‖e‖ = 1)
    (hc : 0 < c) (hδ : 0 < δ) (hε : 0 < ε)
    (hl : ∀ x ∈ ball 0 1 \ {0}, ‖x‖ < δ → dist (‖x‖⁻¹ • x) e < ε →
      c * ‖x‖ ^ (α - 1) * (1 + Real.log (1 / ‖x‖)) ^ (m - 1) ≤ |g x|)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ t : ℝ, 0 < t ∧ ENNReal.ofReal M <
      ENNReal.ofReal (t ^ p) * volume {x ∈ closedBall 0 (1 / 2) | t < |g x|} := by
  obtain ⟨a, q, hq, hlevels⟩ := profile_cone_levels ha1 hm.le he₀ hc hε hl
  let B := c ^ p * q ^ n * volume.real (ball (0 : Point n) 1)
  have hB : 0 < B :=
    mul_pos (by positivity) (positive_real_volume_ball _ one_pos)
  have hlog : Tendsto (fun r : ℝ => 1 + Real.log (1 / r)) (𝓝[>] 0) atTop := by
    simp only [one_div]
    exact tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one)
      (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero)
  have ht := ((tendsto_rpow_atTop (mul_pos (sub_pos.mpr hm) hp)).comp hlog).const_mul_atTop hB
  obtain ⟨r, hr, hbig⟩ := ((small_profile_radii hδ).and
    (ht.eventually (eventually_gt_atTop M))).exists
  have hr1 := (hr.2.trans_le (min_le_right _ _)).trans (by norm_num : (1 : ℝ) / 2 < 1)
  let t := c * r ^ (α - 1) * (1 + Real.log (1 / r)) ^ (m - 1)
  have ht₀ : 0 < t := by
    have := Real.log_pos ((one_lt_div hr.1).mpr hr1)
    have := hr.1
    unfold t
    positivity
  refine ⟨t, ht₀, lt_of_lt_of_le ?_ (mul_le_mul_right (measure_mono (hlevels r hr)) _)⟩
  rw [← ofReal_measureReal (measure_ball_lt_top.ne :
      volume (ball (r • a) (q * r)) ≠ ⊤),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg ht₀.le _)]
  have hmass := profile_level_mass a he hc hq hr.1 hr1 m
  exact (ENNReal.ofReal_lt_ofReal_iff (hM.trans_lt (hbig.trans_eq hmass.symm))).mpr
    (hbig.trans_eq hmass.symm)

end EndpointFN.Profile

end
