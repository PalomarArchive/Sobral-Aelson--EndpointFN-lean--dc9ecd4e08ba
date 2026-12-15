module

public import EndpointFN.Frozen.Point
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Pointwise estimates for first and mixed difference quotients

At a point with a quadratic approximation, mixed differences use only
the three displacements t a, t b and t (a+b). The same bound on the
linear remainder controls these quotients uniformly at every small scale.
-/

public section

open Set Filter Metric
open scoped Topology RealInnerProductSpace

namespace EndpointFN.Foundation

variable {n : ℕ} {v : Point n → ℝ} {d x a b : Point n}
  {A : Point n →L[ℝ] Point n} {ρ t C : ℝ}

/-- The first differences of a function with a bounded linear remainder. -/
theorem first_difference_of_quadratic_bound (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (ha : ‖a‖ = 1) (hd : ‖d‖ ≤ C)
    (hv : ∀ z, ‖z‖ < ρ → |v (x + z) - v x - ⟪d, z⟫| ≤ C * ‖z‖ ^ 2) :
    (∀ t ∈ Ioo (0 : ℝ) (ρ / 2), ‖t⁻¹ * (v (x + t • a) - v x)‖ ≤ 10 * C) ∧
    Tendsto (fun t : ℝ => t⁻¹ * (v (x + t • a) - v x)) (𝓝[>] 0) (𝓝 ⟪d, a⟫) := by
  have hC := (norm_nonneg d).trans hd
  have herr (t : ℝ) (ht : t ∈ Ioo 0 (ρ / 2)) :
      |t⁻¹ * (v (x + t • a) - v x) - ⟪d, a⟫| ≤ C * t := by
    have ht0 := ht.1
    have he : ‖t • a‖ = t := by rw [norm_smul, Real.norm_of_nonneg ht0.le, ha, mul_one]
    have hb := hv (t • a) (he.trans_lt (ht.2.trans (half_lt_self hρ)))
    rw [he, real_inner_smul_right] at hb
    rw [← inv_mul_cancel_left₀ ht0.ne' ⟪d, a⟫, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr ht0)]
    refine (mul_le_mul_of_nonneg_left hb (inv_pos.mpr ht0).le).trans_eq ?_
    field_simp
  constructor
  · intro t ht
    have ht1 : t ≤ 1 := (ht.2.trans (half_lt_self hρ)).le.trans hρ1
    have hinner := abs_real_inner_le_norm d a
    rw [ha, mul_one] at hinner
    have hq := abs_le.mp ((herr t ht).trans (mul_le_of_le_one_right hC ht1))
    rw [Real.norm_eq_abs, abs_le]
    have hda := abs_le.mp (hinner.trans hd)
    constructor <;> linarith only [hq.1, hq.2, hda.1, hda.2, hC]
  · have ht : Tendsto (fun t : ℝ => C * t) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero, id_eq] using
        (tendsto_const_nhds (x := C)).mul (tendsto_id.mono_left
          (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Ioo_mem_nhdsGT (half_pos hρ), ht.eventually (gt_mem_nhds hε)] with t ht' hte
    rw [Real.dist_eq]
    exact (herr t ht').trans_lt hte

private theorem mixed_difference_error (ht : 0 < t) (hC : 0 ≤ C)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hA : ∀ u w, ⟪A u, w⟫ = ⟪A w, u⟫)
    (hv : ∀ z, ‖z‖ ≤ 2*t →
      |v (x + z) - v x - ⟪d, z⟫ - (1/2 : ℝ) * ⟪A z, z⟫| ≤ C * ‖z‖ ^ 2) :
    |t⁻¹ * (t⁻¹ * (v (x + t • b + t • a) - v (x + t • b)) -
      t⁻¹ * (v (x + t • a) - v x)) - ⟪A a, b⟫| ≤ 6 * C := by
  let R (z : Point n) := v (x + z) - v x - ⟪d, z⟫ - (1/2 : ℝ) * ⟪A z, z⟫
  have hta : ‖t • a‖ = t := by rw [norm_smul, Real.norm_of_nonneg ht.le, ha, mul_one]
  have htb : ‖t • b‖ = t := by rw [norm_smul, Real.norm_of_nonneg ht.le, hb, mul_one]
  have hab : ‖t • b + t • a‖ ≤ 2*t := by
    simpa only [hta, htb, two_mul] using norm_add_le (t • b) (t • a)
  have h1 : |R (t • a)| ≤ C * t ^ 2 := by
    simpa only [hta, R] using hv (t • a) (by rw [hta]; linarith only [ht])
  have h2 : |R (t • b)| ≤ C * t ^ 2 := by
    simpa only [htb, R] using hv (t • b) (by rw [htb]; linarith only [ht])
  have h3 : |R (t • b + t • a)| ≤ C * (2*t) ^ 2 :=
    (hv _ hab).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hab _) hC)
  have hR : |R (t • b + t • a) - R (t • b) - R (t • a)| ≤ 6 * C * t ^ 2 := by
    rw [abs_le] at h1 h2 h3 ⊢
    constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have he : (t⁻¹ * (t⁻¹ * (v (x + t • b + t • a) - v (x + t • b)) -
      t⁻¹ * (v (x + t • a) - v x)) - ⟪A a, b⟫) * t ^ 2 =
      R (t • b + t • a) - R (t • b) - R (t • a) := by
    simp only [R, add_assoc, inner_add_right, inner_add_left, map_add, map_smul,
      real_inner_smul_left, real_inner_smul_right, hA b a]
    field_simp
    ring
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos ht)).mp
  rwa [← abs_of_pos (sq_pos_of_pos ht), ← abs_mul, he, abs_of_pos (sq_pos_of_pos ht)]

/-- Mixed differences converge to the symmetric coefficient, including
the diagonal case a = b. The bound uses only the first remainder. -/
theorem mixed_difference_of_peano (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hC : 0 ≤ C) (hA : ∀ u w, ⟪A u, w⟫ = ⟪A w, u⟫)
    (hv : ∀ z, ‖z‖ < ρ → |v (x + z) - v x - ⟪d, z⟫| ≤ C * ‖z‖ ^ 2)
    (hpeano : ∀ ε : ℝ, 0 < ε → ∀ᶠ z in 𝓝 (0 : Point n),
      |v (x + z) - v x - ⟪d, z⟫ - (1/2 : ℝ) * ⟪A z, z⟫| ≤ ε * ‖z‖ ^ 2) :
    (∀ t ∈ Ioo (0 : ℝ) (ρ / 2),
      ‖t⁻¹ * (t⁻¹ * (v (x + t • b + t • a) - v (x + t • b)) -
        t⁻¹ * (v (x + t • a) - v x))‖ ≤ 10 * C) ∧
    Tendsto (fun t : ℝ => t⁻¹ * (t⁻¹ * (v (x + t • b + t • a) - v (x + t • b)) -
      t⁻¹ * (v (x + t • a) - v x))) (𝓝[>] 0) (𝓝 ⟪A a, b⟫) := by
  constructor
  · intro t ht
    have hzero : ∀ u w : Point n, ⟪(0 : Point n →L[ℝ] Point n) u, w⟫ =
        ⟪(0 : Point n →L[ℝ] Point n) w, u⟫ := by simp
    have h := mixed_difference_error (x := x) (v := v) (d := d) ht.1 hC ha hb hzero
      (fun z hz => by
        simpa only [zero_apply, inner_zero_left, mul_zero, sub_zero]
          using hv z (hz.trans_lt (by linarith only [ht.2])))
    rw [Real.norm_eq_abs]
    simpa only [zero_apply, inner_zero_left, sub_zero]
      using h.trans (mul_le_mul_of_nonneg_right (by norm_num : (6 : ℝ) ≤ 10) hC)
  · refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have he : 0 < ε / 7 := by positivity
    obtain ⟨r, hr, hs⟩ := Metric.eventually_nhds_iff.mp (hpeano _ he)
    filter_upwards [Ioo_mem_nhdsGT (half_pos hr)] with t ht
    rw [Real.dist_eq]
    refine (mixed_difference_error (d := d) ht.1 he.le ha hb hA ?_).trans_lt (by linarith only [hε])
    intro z hz
    exact hs (by rw [dist_zero_right]; linarith only [hz, ht.2])

end EndpointFN.Foundation

end
