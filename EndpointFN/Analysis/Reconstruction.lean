module

public import EndpointFN.Frozen.Excess
public import EndpointFN.Frozen.AffineError
import EndpointFN.Analysis.Affine
import EndpointFN.Analysis.Dyadic
import EndpointFN.Analysis.Gauge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reconstruction for the strict and critical estimates

Sections 4 and 5. First convert the essential
affine distances at the dyadic radii into a single Taylor plane. Then use that
same plane both on open balls and at a fixed positive distance.
-/

public section
open Metric Set Filter
open scoped Topology ENNReal RealInnerProductSpace

namespace EndpointFN.Analysis

variable {n : ℕ} {u : Point n → ℝ} {y : Point n}
  {W : ℝ → ℝ} {R a M K : ℝ}

/-- A ball estimate gives both differentiability and the pointwise bound. -/
theorem pointwise_of_weighted_balls {b : Point n} (hR : 0 < R)
    (hc : ContinuousOn W (Ioc 0 R))
    (hz : Tendsto (fun s => s ^ a * W s) (𝓝[>] 0) (𝓝 0))
    (he : ∀ s ∈ Ioc 0 R, ∀ x ∈ ball y s,
      affineError u y b x ≤ M * s ^ (1 + a) * W s) :
    HasGradientAt u b y ∧ affineError u y b y = 0 ∧
    ∀ x ∈ ball y R, x ≠ y →
      affineError u y b x ≤ M * dist x y ^ (1 + a) * W (dist x y) := by
  have hg : ContinuousOn (fun s => M * s ^ (1 + a) * W s) (Ioc 0 R) :=
    ((continuousOn_id.rpow_const (fun _ ht => Or.inl ht.1.ne')).const_mul M).mul hc
  have hp := fun x hx hne => pointwise_of_ball_error (x := x) hg he hx hne
  refine ⟨?_, by simp only [affineError, sub_self, inner_zero_right, abs_zero], hp⟩
  apply gradient_of_pointwise_error (g := fun s => M * (s ^ a * W s)) hR
  · simpa only [mul_zero] using hz.const_mul M
  intro x hx hne
  apply (hp x hx hne).trans
  rw [Real.rpow_add (dist_pos.mpr hne), Real.rpow_one]
  exact le_of_eq (by ring)

/-- A single constant for the passage from the excess to the Taylor plane. -/
theorem reconstruct {a K : ℝ} (ha : 0 < a) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (u : Point n → ℝ) (y : Point n)
      (R M : ℝ) (W : ℝ → ℝ), 0 < R → 0 ≤ M → ContinuousOn u (ball y R) →
      (∀ s ∈ Ioc 0 R, 0 < W s) → AntitoneOn W (Ioc 0 R) →
      (let d := fun j : ℕ => R / 2 ^ j
       (∀ j, W (d (j+1)) ≤ K * W (d j)) ∧
       ∀ j, Summable (fun k : ℕ => d (j+k) ^ a * W (d (j+k))) ∧
         tsum (fun k : ℕ => d (j+k) ^ a * W (d (j+k))) ≤ K * d j ^ a * W (d j)) →
      (∀ s ∈ Ioc 0 R, excess (ball y s) u ≤ ENNReal.ofReal (M * s ^ (1 + a) * W s)) →
      ∃ b : Point n, ∀ s ∈ Ioc 0 R, ∀ x ∈ ball y s,
        affineError u y b x ≤ C * M * s ^ (1 + a) * W s := by
  let B := 1 + 4 * (1 + K) * K
  have hK₀ := zero_lt_one.trans_le hK
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B * 4 * 2 ^ (1 + a), by positivity, ?_⟩
  intro n u y R M W hR hM hu hw hanti htail he
  let d := fun j : ℕ => R / 2 ^ j
  let F := fun j : ℕ => d j ^ a * W (d j)
  have hd (j) : 0 < d j := div_pos hR (pow_pos zero_lt_two j)
  have hdR (j) : d j ≤ R := div_le_self hR.le (one_le_pow₀ one_le_two)
  have hmem (j) : d j ∈ Ioc 0 R := ⟨hd j,hdR j⟩
  have hp (j) := hw _ (hmem j)
  have hF (j) : 0 ≤ F j := mul_nonneg (Real.rpow_nonneg (hd j).le a) (hp j).le
  have grow (j) : F (j+1) ≤ K * F j := by
    have hle : d (j+1) ≤ d j :=
      div_le_div_of_nonneg_left hR.le (pow_pos zero_lt_two _)
        (pow_le_pow_right₀ one_le_two (Nat.le_succ j))
    apply (mul_le_mul (Real.rpow_le_rpow (hd _).le hle ha.le) (htail.1 j)
      (hp _).le (Real.rpow_nonneg (hd j).le _)).trans
    exact le_of_eq (by unfold F; ring)
  have tails : ∀ j, Summable (fun k => F (j+k)) ∧
      tsum (fun k => F (j+k)) ≤ K * F j := by
    intro j
    refine ⟨(htail.2 j).1, ?_⟩
    rw [show K * F j = K * d j ^ a * W (d j) from (mul_assoc _ _ _).symm]
    exact (htail.2 j).2
  have hplanes (j : ℕ) : ∃ p : Point n, ∀ x ∈ ball y (d j),
      affineError u y p x ≤ 4 * M * d j * F j := by
    have hδ := mul_nonneg (mul_nonneg hM (Real.rpow_nonneg (hd j).le (1+a))) (hp j).le
    obtain ⟨p,hp'⟩ := affine_slope_approx (hd j) (hu.mono (ball_subset_ball (hdR j)))
      hδ (he _ (hmem j))
    refine ⟨p, fun x hx => (hp' x hx).trans ?_⟩
    unfold F
    rw [Real.rpow_add (hd j), Real.rpow_one]
    exact le_of_eq (by ring)
  choose p hpp using hplanes
  obtain ⟨b,hb⟩ := dyadic_limit hR hK (mul_nonneg (by norm_num) hM) p F hF grow tails hpp
  have hdy (j : ℕ) : ∀ x ∈ ball y (d j),
      affineError u y b x ≤ B * (4 * M) * d j ^ (1 + a) * W (d j) := by
    intro x hx
    apply (hb j x hx).trans
    rw [Real.rpow_add (hd j), Real.rpow_one]
    exact le_of_eq (by change B * (4 * M) * d j * F j = _; unfold F; ring)
  refine ⟨b, ?_⟩
  intro s hs x hx
  have hm : 0 ≤ B * (4 * M) := mul_nonneg hB.le (mul_nonneg (by norm_num) hM)
  apply (dyadic_interpolation hR ha hm hw hanti hdy s hs x hx).trans
  exact le_of_eq (by ring)

/-- The log weight yields one Taylor plane for the all-radius and pointwise conclusions. -/
theorem reconstruct_log {a m : ℝ} (ha : 0 < a) (hh : 0 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (u : Point n → ℝ) (y : Point n)
      (R M : ℝ), 0 < R → 0 ≤ M → ContinuousOn u (ball y R) →
      let W := fun s : ℝ => (1 + Real.log (R / s)) ^ m
      (∀ s ∈ Ioc 0 R, excess (ball y s) u ≤ ENNReal.ofReal (M * s ^ (1 + a) * W s)) →
      ∃ b : Point n, HasGradientAt u b y ∧ affineError u y b y = 0 ∧
        (∀ s ∈ Ioc 0 R, ∀ x ∈ ball y s,
          affineError u y b x ≤ C * M * s ^ (1 + a) * W s) ∧
        ∀ x ∈ ball y R, x ≠ y →
          affineError u y b x ≤ C * M * dist x y ^ (1 + a) * W (dist x y) := by
  obtain ⟨K,hK,ht⟩ := log_pow_dyadic_tails ha hh
  obtain ⟨C,hC,hrec⟩ := reconstruct ha hK
  refine ⟨C,hC,?_⟩
  intro n u y R M hR hM hu W he
  obtain ⟨hc,hw,ha',hg,hs⟩ := ht R hR
  obtain ⟨b,hb⟩ := hrec n u y R M W hR hM hu hw ha' ⟨hg,hs a (Or.inl rfl)⟩ he
  obtain ⟨hd,hzero,hp⟩ :=
    pointwise_of_weighted_balls hR hc (tendsto_rpow_mul_log_pow ha hh hR) hb
  exact ⟨b, hd, hzero, hb, hp⟩

/-- The critical weight yields one Taylor plane for the all-radius and pointwise conclusions. -/
theorem reconstruct_critical {a A : ℝ} (ha : 0 < a) (hh : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (u : Point n → ℝ) (y : Point n)
      (R M : ℝ), 0 < R → 0 ≤ M → ContinuousOn u (ball y R) →
      let W := fun s : ℝ => Real.exp (A * Real.sqrt (1 + Real.log (R / s)))
      (∀ s ∈ Ioc 0 R, excess (ball y s) u ≤ ENNReal.ofReal (M * s ^ (1 + a) * W s)) →
      ∃ b : Point n, HasGradientAt u b y ∧ affineError u y b y = 0 ∧
        (∀ s ∈ Ioc 0 R, ∀ x ∈ ball y s,
          affineError u y b x ≤ C * M * s ^ (1 + a) * W s) ∧
        ∀ x ∈ ball y R, x ≠ y →
          affineError u y b x ≤ C * M * dist x y ^ (1 + a) * W (dist x y) := by
  obtain ⟨K,hK,ht⟩ := exp_sqrt_dyadic_tails ha hh
  obtain ⟨C,hC,hrec⟩ := reconstruct ha hK
  refine ⟨C,hC,?_⟩
  intro n u y R M hR hM hu W he
  obtain ⟨hc,hw,ha',hg,hs⟩ := ht R hR
  obtain ⟨b,hb⟩ := hrec n u y R M W hR hM hu hw ha' ⟨hg,hs a (Or.inl rfl)⟩ he
  obtain ⟨hd,hzero,hp⟩ :=
    pointwise_of_weighted_balls hR hc (tendsto_rpow_mul_exp_sqrt ha hh hR) hb
  exact ⟨b, hd, hzero, hb, hp⟩

end EndpointFN.Analysis

end
