module

public import EndpointFN.Frozen.Point
import EndpointFN.Foundation.MaximalCover
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

/-! # Positive-volume level sets inside a cone

A single ball around e/2 lies in the given cone and punctured unit ball.
Its positive dilations retain their directions, and supply a common family
of lower bounds for the distribution function and the strong integral.
-/

public section

open MeasureTheory Set Metric Filter
open scoped Topology

namespace EndpointFN.Profile

open EndpointFN.Foundation

variable {n : ℕ} {e a : Point n} {ε α m p c δ q r : ℝ} {g : Point n → ℝ}

/-- Dilates of an interior ball stay in the cone and have controlled radial distance. -/
theorem exists_profile_cone_ball (he : ‖e‖ = 1) (hε : 0 < ε) :
    ∃ (a : Point n) (q : ℝ), 0 < q ∧ ∀ r : ℝ, 0 < r →
      ∀ x ∈ ball (r • a) (q * r), x ≠ 0 ∧ ‖x‖ < r ∧ dist (‖x‖⁻¹ • x) e < ε := by
  let a := (1 / 2 : ℝ) • e
  have ha : ‖a‖ = 1 / 2 := by
    unfold a
    rw [norm_smul, he, mul_one, Real.norm_of_nonneg (by norm_num)]
  have hd : ‖a‖⁻¹ • a = e := by
    rw [ha]
    exact inv_smul_smul₀ (by norm_num : (1 / 2 : ℝ) ≠ 0) e
  have hv : ContinuousAt (fun x : Point n => ‖x‖⁻¹ • x) a :=
    (continuous_norm.continuousAt.inv₀ (by rw [ha]; norm_num)).smul continuousAt_id
  have hdir : ∀ᶠ x in 𝓝 a, dist (‖x‖⁻¹ • x) e < ε :=
    hv (isOpen_ball.mem_nhds (show ‖a‖⁻¹ • a ∈ ball e ε by rw [mem_ball, hd, dist_self]; exact hε))
  have hunit : ∀ᶠ x in 𝓝 a, ‖x‖ ∈ Ioo (0 : ℝ) 1 :=
    continuous_norm.continuousAt (Ioo_mem_nhds (by rw [ha]; norm_num) (by rw [ha]; norm_num))
  obtain ⟨q, hq, hball⟩ := Metric.mem_nhds_iff.mp (hunit.and hdir)
  refine ⟨a, q, hq, ?_⟩
  intro r hr x hx
  have hy : r⁻¹ • x ∈ ball a q := by
    rw [mem_ball]
    apply (mul_lt_mul_iff_right₀ hr).mp
    rw [← Real.norm_of_nonneg hr.le, ← dist_smul₀, Real.norm_of_nonneg hr.le,
      smul_inv_smul₀ hr.ne', mul_comm r]
    exact hx
  obtain ⟨⟨hy₀, hy₁⟩, hyd⟩ := hball hy
  have hn : ‖r⁻¹ • x‖ = r⁻¹ * ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [hn] at hy₀ hy₁ hyd
  refine ⟨fun h => ?_, ?_, ?_⟩
  · rw [h, norm_zero, mul_zero] at hy₀
    exact lt_irrefl _ hy₀
  · rwa [inv_mul_lt_iff₀ hr, mul_one] at hy₁
  · rwa [mul_inv_rev, inv_inv, mul_smul, smul_inv_smul₀ hr.ne'] at hyd

/-- For m ≥ 1 the critical radial weight decreases strictly as the radius increases. -/
private theorem profile_weight_strict_anti (ha1 : α < 1) (hm : 1 ≤ m) (hc : 0 < c)
    {s : ℝ} (hs : 0 < s) (hsr : s < r) (hr : r < 1) :
    c * r ^ (α - 1) * (1 + Real.log (1 / r)) ^ (m - 1) <
      c * s ^ (α - 1) * (1 + Real.log (1 / s)) ^ (m - 1) := by
  have hr₀ := hs.trans hsr
  have hpos := Real.log_pos ((one_lt_div hr₀).mpr hr)
  have hlog := Real.log_le_log (one_div_pos.mpr hr₀) (one_div_le_one_div_of_le hs hsr.le)
  have hw := Real.rpow_le_rpow (by positivity : 0 ≤ 1 + Real.log (1 / r))
    (add_le_add_right hlog 1) (sub_nonneg.mpr hm)
  have hpow := Real.rpow_lt_rpow_of_neg hs hsr (sub_neg.mpr ha1)
  exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hpow hc) (by positivity)).trans_le
    (mul_le_mul_of_nonneg_left hw (by positivity))

/-- At each small radius the compact half-ball contains a level set with
a ball of proportional radius. This concerns the actual source g. -/
theorem profile_cone_levels (ha1 : α < 1) (hm : 1 ≤ m)
    (he : ‖e‖ = 1) (hc : 0 < c) (hε : 0 < ε)
    (hl : ∀ x ∈ ball 0 1 \ {0}, ‖x‖ < δ → dist (‖x‖⁻¹ • x) e < ε →
      c * ‖x‖ ^ (α - 1) * (1 + Real.log (1 / ‖x‖)) ^ (m - 1) ≤ |g x|) :
    ∃ (a : Point n) (q : ℝ), 0 < q ∧ ∀ r ∈ Ioo 0 (min δ (1 / 2)),
      let t := c * r ^ (α - 1) * (1 + Real.log (1 / r)) ^ (m - 1)
      ball (r • a) (q * r) ⊆ {x ∈ closedBall 0 (1 / 2) | t < |g x|} := by
  obtain ⟨a, q, hq, hball⟩ := exists_profile_cone_ball he hε
  refine ⟨a, q, hq, ?_⟩
  intro r hr t x hx
  obtain ⟨hx₀, hxr, hdir⟩ := hball r hr.1 x hx
  have hhalf := hr.2.trans_le (min_le_right _ _)
  have hr₁ := hhalf.trans (by norm_num : (1 : ℝ) / 2 < 1)
  refine ⟨ball_subset_closedBall (mem_ball_zero_iff.mpr (hxr.trans hhalf)), ?_⟩
  exact (profile_weight_strict_anti ha1 hm hc (norm_pos_iff.mpr hx₀) hxr hr₁).trans_le
    (hl x ⟨mem_ball_zero_iff.mpr (hxr.trans hr₁), hx₀⟩
      (hxr.trans (hr.2.trans_le (min_le_left _ _))) hdir)

/-- Exact mass of the lower level times the volume of the inscribed ball. -/
theorem profile_level_mass (a : Point n) (he : p * (1 - α) = (n : ℝ))
    (hc : 0 < c) (hq : 0 < q) (hr : 0 < r) (hr1 : r < 1) (m : ℝ) :
    (c * r ^ (α - 1) * (1 + Real.log (1 / r)) ^ (m - 1)) ^ p *
      volume.real (ball (r • a) (q * r)) =
      (c ^ p * q ^ n * volume.real (ball (0 : Point n) 1)) *
      (1 + Real.log (1 / r)) ^ ((m - 1) * p) := by
  have hb := Real.log_pos ((one_lt_div hr).mpr hr1)
  have he' : (α - 1) * p = -(n : ℝ) := by rw [← he]; ring
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hc.le (by positivity),
    ← Real.rpow_mul hr.le, he', Real.rpow_neg hr.le, Real.rpow_natCast,
    ← Real.rpow_mul (by positivity), real_volume_ball _ (mul_pos hq hr), mul_pow]
  have hcancel : (r ^ n)⁻¹ * r ^ n = 1 := inv_mul_cancel₀ (by positivity)
  calc
    _ = c ^ p * q ^ n * volume.real (ball (0 : Point n) 1) *
        (1 + Real.log (1 / r)) ^ ((m - 1) * p) * ((r ^ n)⁻¹ * r ^ n) := by ring
    _ = _ := by rw [hcancel, mul_one]

end EndpointFN.Profile

end
