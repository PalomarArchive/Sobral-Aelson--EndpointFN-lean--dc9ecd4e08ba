module

public import EndpointFN.Frozen.Point
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Dyadic difference quotients

A superlinear bound on symmetric second differences controls both the error between
successive directional quotients and their failure to be additive. The limit is a
continuous real linear map, with a quantitative first-order remainder.
-/

public section

open Filter Metric
open scoped Topology

namespace EndpointFN.Foundation

variable {n : ℕ} {u : Point n → ℝ} {x : Point n} {a R K : ℝ}

private noncomputable def dyadicSlope (u : Point n → ℝ) (x v : Point n) (j : ℕ) : ℝ :=
  2 ^ j * (u (x + ((2 : ℝ)⁻¹ ^ j) • v) - u x)

private lemma half_pow_rpow (a : ℝ) (j : ℕ) :
    2 ^ j * ((2 : ℝ)⁻¹ ^ j) ^ (1 + a) = ((2 : ℝ)⁻¹ ^ a) ^ j := by
  have h : 0 < (2 : ℝ)⁻¹ := inv_pos.mpr zero_lt_two
  rw [← Real.rpow_natCast_mul h.le, mul_comm (j : ℝ), Real.rpow_mul_natCast h.le,
    ← mul_pow, Real.rpow_add h, Real.rpow_one, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]

private lemma scale_lt {v : Point n} {j : ℕ} (hv : (2 : ℝ)⁻¹ ^ j * ‖v‖ < R) :
    ‖((2 : ℝ)⁻¹ ^ (j + 1)) • v‖ < R ∧
      ‖((2 : ℝ)⁻¹ ^ (j + 1)) • v‖ ≤ (2 : ℝ)⁻¹ ^ j * ‖v‖ := by
  have h : (2 : ℝ)⁻¹ ^ (j + 1) ≤ (2 : ℝ)⁻¹ ^ j := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) (by norm_num)
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hle := mul_le_mul_of_nonneg_right h (norm_nonneg v)
  exact ⟨hle.trans_lt hv, hle⟩

/-- The midpoint of the two sample points is the next sample in the sum direction. -/
private lemma dyadicSlope_midpoint (ha : 0 < a) (hK : 0 ≤ K)
    (hd : ∀ y ∈ ball x R, ∀ v, ‖v‖ < R →
      |u (y + v) + u (y - v) - 2 * u y| ≤ K * ‖v‖ ^ (1 + a))
    (v w : Point n) (j : ℕ) (hplus : (2 : ℝ)⁻¹ ^ j * ‖v + w‖ < R)
    (hminus : (2 : ℝ)⁻¹ ^ j * ‖v - w‖ < R) :
    dist (dyadicSlope u x v j + dyadicSlope u x w j) (dyadicSlope u x (v + w) (j + 1)) ≤
      K * ‖v - w‖ ^ (1 + a) * ((2 : ℝ)⁻¹ ^ a) ^ j := by
  let y := x + ((2 : ℝ)⁻¹ ^ (j + 1)) • (v + w)
  let z := ((2 : ℝ)⁻¹ ^ (j + 1)) • (v - w)
  have hy : y ∈ ball x R := by
    rw [mem_ball, dist_eq_norm, show y - x = _ from add_sub_cancel_left _ _]
    exact (scale_lt hplus).1
  have hyz : y + z = x + ((2 : ℝ)⁻¹ ^ j) • v := by
    unfold y z
    rw [pow_succ]
    module
  have hyz' : y - z = x + ((2 : ℝ)⁻¹ ^ j) • w := by
    unfold y z
    rw [pow_succ]
    module
  have hz := scale_lt hminus
  calc
    _ = 2 ^ j * |u (y + z) + u (y - z) - 2 * u y| := by
      rw [Real.dist_eq, ← abs_of_nonneg (pow_nonneg zero_le_two j : (0 : ℝ) ≤ 2 ^ j),
        ← abs_mul, hyz, hyz']
      congr 1
      unfold dyadicSlope y
      rw [pow_succ (2 : ℝ) j]
      ring
    _ ≤ 2 ^ j * (K * ((2 : ℝ)⁻¹ ^ j * ‖v - w‖) ^ (1 + a)) := by
      refine mul_le_mul_of_nonneg_left ((hd y hy z hz.1).trans ?_) (by positivity)
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hz.2 (by positivity)) hK
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (norm_nonneg _), ← half_pow_rpow a j]
      ring

private lemma dyadicSlope_step (ha : 0 < a) (hK : 0 ≤ K)
    (hd : ∀ y ∈ ball x R, ∀ v, ‖v‖ < R →
      |u (y + v) + u (y - v) - 2 * u y| ≤ K * ‖v‖ ^ (1 + a))
    (v : Point n) (j : ℕ) (hv : (2 : ℝ)⁻¹ ^ j * ‖v‖ < R) :
    dist (dyadicSlope u x v j) (dyadicSlope u x v (j + 1)) ≤
      K * ‖v‖ ^ (1 + a) * ((2 : ℝ)⁻¹ ^ a) ^ j := by
  have h0 : dyadicSlope u x 0 j = 0 := by
    simp only [dyadicSlope, smul_zero, add_zero, sub_self, mul_zero]
  simpa only [h0, add_zero, sub_zero] using dyadicSlope_midpoint ha hK hd v 0 j
    (by rwa [add_zero]) (by rwa [sub_zero])

private lemma eventually_small_direction (hR : 0 < R) (v : Point n) :
    ∀ᶠ j : ℕ in atTop, (2 : ℝ)⁻¹ ^ j * ‖v‖ < R := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)).mul_const ‖v‖
  rw [zero_mul] at h
  exact h.eventually (gt_mem_nhds hR)

/-- Large directions enter the controlled ball after a finite number of halvings. -/
private lemma dyadicSlope_tendsto (ha : 0 < a) (hK : 0 ≤ K) (hR : 0 < R)
    (hd : ∀ y ∈ ball x R, ∀ v, ‖v‖ < R →
      |u (y + v) + u (y - v) - 2 * u y| ≤ K * ‖v‖ ^ (1 + a))
    (v : Point n) : ∃ d : ℝ, Tendsto (dyadicSlope u x v) atTop (𝓝 d) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_small_direction hR v)
  let q := (2 : ℝ)⁻¹ ^ a
  have hq : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) ha
  have hstep (j : ℕ) :
      dist (dyadicSlope u x v (j + N)) (dyadicSlope u x v (j + 1 + N)) ≤
        K * ‖v‖ ^ (1 + a) * q ^ N * q ^ j := by
    rw [Nat.add_right_comm j 1 N, mul_assoc, mul_comm (q ^ N), ← pow_add]
    exact dyadicSlope_step ha hK hd v _ (hN _ (Nat.le_add_left _ _))
  obtain ⟨d, hlim⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (f := fun j => dyadicSlope u x v (j + N)) q _ hq hstep)
  exact ⟨d, (tendsto_add_atTop_iff_nat N).mp hlim⟩

/-- The midpoint defect decays at the same geometric rate as the consecutive errors. -/
private lemma dyadicSlope_add (ha : 0 < a) (hK : 0 ≤ K) (hR : 0 < R)
    (hd : ∀ y ∈ ball x R, ∀ v, ‖v‖ < R →
      |u (y + v) + u (y - v) - 2 * u y| ≤ K * ‖v‖ ^ (1 + a))
    {d : Point n → ℝ} (hlim : ∀ v, Tendsto (dyadicSlope u x v) atTop (𝓝 (d v)))
    (v w : Point n) : d (v + w) = d v + d w := by
  have ht := ((hlim v).add (hlim w)).dist ((tendsto_add_atTop_iff_nat 1).mpr (hlim (v + w)))
  have hq : (2 : ℝ)⁻¹ ^ a < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) ha
  have hzero := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (Real.rpow_nonneg (by norm_num) a) hq).const_mul (K * ‖v - w‖ ^ (1 + a))
  rw [mul_zero] at hzero
  symm
  apply dist_eq_zero.mp
  refine tendsto_nhds_unique ht (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hzero)
  filter_upwards [eventually_small_direction hR (v + w),
    eventually_small_direction hR (v - w)] with j hj hj'
  exact dyadicSlope_midpoint ha hK hd v w j hj hj'

/-- A locally controlled additive approximation to the increment of a continuous function
is continuous at zero, hence real linear. -/
private lemma continuousAt_of_additive_approximation {d : Point n →+ ℝ} {M : ℝ}
    (ha : 0 < a) (hR : 0 < R) (hu : ContinuousAt u x)
    (he : ∀ v, ‖v‖ < R → |u (x + v) - u x - d v| ≤ M * ‖v‖ ^ (1 + a)) :
    ContinuousAt d 0 := by
  have hpow : Tendsto (fun v : Point n => M * ‖v‖ ^ (1 + a)) (𝓝 0) (𝓝 0) := by
    have h := (continuousAt_id.norm.rpow_const
      (x := (0 : Point n)) (p := 1 + a) (Or.inr (by positivity))).const_mul M
    simpa only [ContinuousAt, id_eq, norm_zero, Real.zero_rpow (by positivity : 1 + a ≠ 0),
      mul_zero] using h
  have hinc : Tendsto (fun v => u (x + v) - u x) (𝓝 0) (𝓝 0) := by
    have h : Tendsto (fun v : Point n => x + v) (𝓝 0) (𝓝 x) := by
      simpa only [add_zero, id_eq] using
        (tendsto_const_nhds (x := x)).add (tendsto_id (x := 𝓝 (0 : Point n)))
    simpa only [sub_self, Function.comp_apply] using (hu.tendsto.comp h).sub_const (u x)
  have herr : Tendsto (fun v => u (x + v) - u x - d v) (𝓝 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hpow
    filter_upwards [ball_mem_nhds (0 : Point n) hR] with v hv
    rw [Real.norm_eq_abs]
    exact he v (by simpa only [mem_ball, dist_zero_right] using hv)
  rw [ContinuousAt, map_zero]
  simpa only [sub_sub_cancel, sub_zero] using hinc.sub herr

/-- Symmetric second differences of order `1 + a` give one linear approximation,
with the geometric sum `1 / (1 - 2⁻ᵃ)` independent of dimension and radius. -/
theorem exists_linear_approximation_of_second_difference (ha : 0 < a) (hK : 0 ≤ K)
    (hR : 0 < R) (hu : ContinuousAt u x)
    (hd : ∀ y ∈ ball x R, ∀ v, ‖v‖ < R →
      |u (y + v) + u (y - v) - 2 * u y| ≤ K * ‖v‖ ^ (1 + a)) :
    ∃ L : Point n →L[ℝ] ℝ, ∀ v, ‖v‖ < R →
      |u (x + v) - u x - L v| ≤ (1 - (2 : ℝ)⁻¹ ^ a)⁻¹ * K * ‖v‖ ^ (1 + a) := by
  choose d hlim using dyadicSlope_tendsto ha hK hR hd
  have hadd := dyadicSlope_add ha hK hR hd hlim
  have hd0 : d 0 = 0 := by
    have h := hadd 0 0
    rw [zero_add, eq_comm, add_eq_left] at h
    exact h
  let D : Point n →+ ℝ := ⟨⟨d, hd0⟩, hadd⟩
  have hq : (2 : ℝ)⁻¹ ^ a < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) ha
  have he (v : Point n) (hv : ‖v‖ < R) :
      |u (x + v) - u x - D v| ≤ (1 - (2 : ℝ)⁻¹ ^ a)⁻¹ * K * ‖v‖ ^ (1 + a) := by
    have hstep (j : ℕ) : (2 : ℝ)⁻¹ ^ j * ‖v‖ < R :=
      (mul_le_of_le_one_left (norm_nonneg v)
        (pow_le_one₀ (by norm_num) (by norm_num))).trans_lt hv
    have hb := dist_le_of_le_geometric_of_tendsto₀ _ _ hq
      (fun j => dyadicSlope_step ha hK hd v j (hstep j)) (hlim v)
    rw [Real.dist_eq, div_eq_inv_mul, ← mul_assoc] at hb
    simpa only [dyadicSlope, pow_zero, one_smul, one_mul, D, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk] using hb
  have hc := continuous_of_continuousAt_zero D
    (continuousAt_of_additive_approximation ha hR hu he)
  exact ⟨D.toRealLinearMap hc, he⟩

end EndpointFN.Foundation

end
