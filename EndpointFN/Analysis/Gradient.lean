module

public import EndpointFN.Frozen.ExpandsAt
public import EndpointFN.Frozen.IsModulus
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prescribed gradients and their local modulus

For Lemma 4.4, use open balls throughout. Take a right limit in the radius for
differentiability, and compare both affine functions on the ball of half the
distance centered at the midpoint for the gradient estimate.
-/

public section
noncomputable section

open Set Metric Filter
open scoped Topology ENNReal RealInnerProductSpace

namespace EndpointFN.Analysis

variable {n : ℕ} {U K : Set (Point n)} {u : Point n → ℝ}
  {D : ℝ≥0∞} {w : ℝ → ℝ} {R M : ℝ} {x y z p q : Point n}

/-- Every scale up to the radius of a contained ball lies in the modulus domain. -/
theorem ofReal_radius_le_ediam (hn : 2 ≤ n) (hR : 0 < R) (hball : ball y R ⊆ U) :
    ENNReal.ofReal R ≤ ediam U := by
  let : NeZero n := ⟨by omega⟩
  calc
    ENNReal.ofReal R ≤ ENNReal.ofReal (diam (ball y R)) := by
      rw [diam_ball_eq y hR.le]
      exact ENNReal.ofReal_le_ofReal (by linarith only [hR])
    _ ≤ ediam (ball y R) := ENNReal.ofReal_toReal_le
    _ ≤ ediam U := ediam_mono hball

/-- Approach the distance from above, keeping the test point strictly inside each ball. -/
theorem affineError_le_of_expands_at (hw : is_modulus D w) (hD : ENNReal.ofReal R ≤ D)
    (hy : expands_at u w R M y p) (hx : dist x y < R) :
    affineError u y p x ≤ M * dist x y * w (dist x y) := by
  have hw' : Tendsto w (𝓝[>] (dist x y)) (𝓝 (w (dist x y))) := by
    apply (hw.1 (dist x y) ⟨dist_nonneg, (ENNReal.ofReal_le_ofReal hx.le).trans hD⟩).tendsto.mono_left
    refine nhdsWithin_le_iff.mpr (mem_of_superset (Ioc_mem_nhdsGT hx) ?_)
    exact fun r hr ↦ ⟨dist_nonneg.trans hr.1.le, (ENNReal.ofReal_le_ofReal hr.2).trans hD⟩
  have hdist : Tendsto (fun r : ℝ ↦ r) (𝓝[>] (dist x y)) (𝓝 (dist x y)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto ((hdist.const_mul M).mul hw')
  filter_upwards [Ioc_mem_nhdsGT hx] with r hr
  exact hy r (dist_nonneg.trans_lt hr.1) hr.2 x (mem_ball.mpr hr.1)

private theorem exists_mul_modulus_lt (hw : is_modulus D w) (C : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ r : ℝ, 0 ≤ r → ENNReal.ofReal r ≤ D → r < δ → C * w r < ε := by
  have hc := (hw.1 0 ⟨le_rfl, by rw [ENNReal.ofReal_zero]; exact bot_le⟩).const_mul C
  obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.mp hc ε hε
  refine ⟨δ, hδ, fun r hr hrD hrδ ↦ ?_⟩
  have h' := h ⟨hr, hrD⟩ (by rwa [Real.dist_eq, sub_zero, abs_of_nonneg hr])
  rw [Real.dist_eq, hw.2.2.1, mul_zero, sub_zero] at h'
  exact (le_abs_self _).trans_lt h'

/-- A fixed slope in the expansion is the ambient gradient at the center. -/
theorem hasGradientAt_of_expands_at (hw : is_modulus D w) (hD : ENNReal.ofReal R ≤ D)
    (hR : 0 < R) (hy : expands_at u w R M y p) :
    HasGradientAt u p y := by
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := exists_mul_modulus_lt hw M hε
  filter_upwards [ball_mem_nhds y hR, ball_mem_nhds y hδ] with x hx hx'
  have hM := h (dist x y) dist_nonneg
    ((ENNReal.ofReal_le_ofReal (mem_ball.mp hx).le).trans hD) (mem_ball.mp hx')
  rw [Real.norm_eq_abs, ← dist_eq_norm]
  calc
    affineError u y p x ≤ M * dist x y * w (dist x y) :=
      affineError_le_of_expands_at hw hD hy (mem_ball.mp hx)
    _ = M * w (dist x y) * dist x y := mul_right_comm _ _ _
    _ ≤ ε * dist x y := mul_le_mul_of_nonneg_right hM.le dist_nonneg

/-- Test a bounded affine function at two opposite points at half the ball radius. -/
theorem norm_mul_radius_le_of_affine_bound (a : ℝ) (hR : 0 < R)
    (h : ∀ t ∈ ball y R, |a + ⟪p, t - y⟫| ≤ M) :
    ‖p‖ * R ≤ 2 * M := by
  by_cases hp : p = 0
  · have hM := (abs_nonneg _).trans (h y (mem_ball_self hR))
    rw [hp, norm_zero, zero_mul]
    exact mul_nonneg zero_le_two hM
  have hp' := norm_ne_zero_iff.mpr hp
  let e := ‖p‖⁻¹ • p
  have he : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_smul, Real.norm_of_nonneg
      (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hp']
  have hpe : ⟪p, e⟫ = ‖p‖ := by
    dsimp only [e]
    rw [real_inner_smul_right,
      real_inner_self_eq_norm_mul_norm, inv_mul_cancel_left₀ hp']
  let v := (R / 2) • e
  have hv : ‖v‖ < R := by
    dsimp only [v]
    rw [norm_smul, he, mul_one,
      Real.norm_of_nonneg (half_pos hR).le]
    exact half_lt_self hR
  have hpv : ⟪p, v⟫ = (R / 2) * ‖p‖ := by
    dsimp only [v]
    rw [real_inner_smul_right, hpe]
  have h₁ := h (y + v) (by rwa [mem_ball, dist_eq_norm, add_sub_cancel_left])
  have h₂ := h (y - v) (by rwa [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg])
  rw [add_sub_cancel_left, hpv] at h₁
  rw [sub_sub_cancel_left, inner_neg_right, hpv] at h₂
  linarith only [(abs_le.mp h₁).2, (abs_le.mp h₂).1]

/-- The half-distance ball at the midpoint is contained in both open test balls. -/
theorem norm_sub_le_of_expands_at (hx : expands_at u w R M x p)
    (hz : expands_at u w R M z q) (hd : 0 < dist x z) (hdR : dist x z ≤ R) :
    ‖p - q‖ ≤ 8 * M * w (dist x z) := by
  let m := midpoint ℝ x z
  let d := dist x z
  have hmx : ball m (d / 2) ⊆ ball x d := by
    apply ball_subset_ball'
    dsimp only [m, d]
    rw [dist_midpoint_left, Real.norm_of_nonneg zero_le_two]
    linarith only
  have hmz : ball m (d / 2) ⊆ ball z d := by
    apply ball_subset_ball'
    dsimp only [m, d]
    rw [dist_midpoint_right, Real.norm_of_nonneg zero_le_two]
    linarith only
  let a := (u x + ⟪p, m - x⟫) - (u z + ⟪q, m - z⟫)
  have h : ∀ t ∈ ball m (d / 2), |a + ⟪p - q, t - m⟫| ≤ 2 * (M * d * w d) := by
    intro t ht
    have ht' := add_le_add (hz d hd hdR t (hmz ht)) (hx d hd hdR t (hmx ht))
    have ha : a + ⟪p - q, t - m⟫ =
        (u t - u z - ⟪q, t - z⟫) - (u t - u x - ⟪p, t - x⟫) := by
      simp only [a, inner_sub_left, inner_sub_right]
      ring
    rw [ha, two_mul]
    exact (abs_sub _ _).trans ht'
  have h' := norm_mul_radius_le_of_affine_bound a (half_pos hd) h
  apply (mul_le_mul_iff_left₀ hd).mp
  change ‖p - q‖ * d ≤ 8 * M * w d * d
  linarith only [h']

/-- A uniform modulus bound at small distances gives continuity on an arbitrary set. -/
theorem continuousOn_of_norm_sub_le_modulus (hw : is_modulus D w) (hD : ediam K ≤ D)
    (hR : 0 < R) {v : Point n → Point n}
    (h : ∀ x ∈ K, ∀ z ∈ K, 0 < dist x z → dist x z < R →
        ‖v x - v z‖ ≤ M * w (dist x z)) :
    ContinuousOn v K := by
  rw [Metric.continuousOn_iff]
  intro z hz ε hε
  obtain ⟨δ, hδ, hδ'⟩ := exists_mul_modulus_lt hw M hε
  refine ⟨min R δ, lt_min hR hδ, fun x hx hxz ↦ ?_⟩
  rcases eq_or_ne x z with rfl | hne
  · rwa [dist_self]
  obtain ⟨hdR, hdδ⟩ := lt_min_iff.mp hxz
  have hdD : ENNReal.ofReal (dist x z) ≤ D := by
    rw [← edist_dist]
    exact (edist_le_ediam_of_mem hx hz).trans hD
  rw [dist_eq_norm]
  exact (h x hx z hz (dist_pos.mpr hne) hdR).trans_lt (hδ' _ dist_nonneg hdD hdδ)

/-- The qualitative conclusions and the small-distance estimate of Lemma 4.4. -/
theorem gradient_local_of_expansions (hn : 2 ≤ n) (hw : is_modulus (ediam U) w)
    (hR : 0 < R) (hball : ∀ y ∈ K, ball y R ⊆ U) {b : Point n → Point n}
    (h : ∀ y ∈ K, expands_at u w R M y (b y)) :
    (∀ y ∈ K, HasGradientAt u (b y) y) ∧
    (∀ x ∈ K, ∀ z ∈ K, 0 < dist x z → dist x z < R / 4 →
      ‖gradient u x - gradient u z‖ ≤ 8 * M * w (dist x z)) ∧
    ContinuousOn (gradient u) K := by
  have hg : ∀ y ∈ K, HasGradientAt u (b y) y :=
    fun y hy ↦ hasGradientAt_of_expands_at hw
      (ofReal_radius_le_ediam hn hR (hball y hy)) hR (h y hy)
  have hsmall : ∀ x ∈ K, ∀ z ∈ K, 0 < dist x z → dist x z < R / 4 →
      ‖gradient u x - gradient u z‖ ≤ 8 * M * w (dist x z) := by
    intro x hx z hz hd hdR
    rw [(hg x hx).gradient, (hg z hz).gradient]
    exact norm_sub_le_of_expands_at (h x hx) (h z hz) hd (by linarith only [hdR, hR])
  have hKU : K ⊆ U := fun y hy ↦ hball y hy (mem_ball_self hR)
  exact ⟨hg, hsmall,
    continuousOn_of_norm_sub_le_modulus hw (ediam_mono hKU) (by positivity) hsmall⟩

end EndpointFN.Analysis
end
end
