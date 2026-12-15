/-
Copyright (c) 2026 PDEAtlas Team. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: PDEAtlas Team

Adapted from PDEAtlas revision 5300436219a68f880bcf0f57e45d7e4ad179e660.
replaced classical coefficients/drift with the shifted-viscosity
estimate and its associated similarity, doubled PDE buffer, arbitrary positive scale,
and registered E carrier. Retained the real-volume image/monotonicity argument.
-/
/-
Copyright (c) 2026 PDEAtlas Team. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: PDEAtlas Team

Adapted from PDEAtlas revision 5300436219a68f880bcf0f57e45d7e4ad179e660.
selected two affine image formulas; registered E carrier and explicit n.
-/
/-
EndpointFN adaptation. See NOTICE.md for provenance.
The unscaled input is a real lower mass on the unit ball. The transformed
predicate is the ordinary upper Pucci inequality for the negative function.
-/
module

public import EndpointFN.Foundation.PucciSimilarity
import Mathlib.Tactic.Ring

/-! # Sublevel measure under translation, dilation and level normalization

Use the same change of variables for the viscosity inequality, the point with
small value and the sublevel set. The Jacobian is a fixed power of the radius.
-/

public section

open Set Metric MeasureTheory
open scoped Pointwise

namespace EndpointFN.Foundation

/-- Lebesgue volume of a translated and dilated set, with no measurability condition. -/
theorem volume_image_const_add_smul {n : ℕ} (z : Point n) {r : ℝ}
    (hr : 0 ≤ r) (S : Set (Point n)) :
    volume (Set.image (fun x => z + r • x) S) = ENNReal.ofReal (r ^ n) * volume S := by
  have he : Set.image (fun x => z + r • x) S = Set.image (fun x => z + x) (r • S) := by
    rw [← image_smul, image_image]
  rw [he, image_add_left, measure_preimage_add, Measure.addHaar_smul_of_nonneg volume hr,
    finrank_euclideanSpace_fin]

theorem volume_real_image_const_add_smul {n : ℕ} (z : Point n) {r : ℝ}
    (hr : 0 ≤ r) (S : Set (Point n)) :
    volume.real (Set.image (fun x => z + r • x) S) = r ^ n * volume.real S := by
  simp only [measureReal_def, volume_image_const_add_smul z hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr n)]

/-- The unit-scale sublevel lower bound supplies one pair of constants for all
centers, radii and positive starting levels of the cube iteration. -/
theorem exists_scaled_sublevel_of_pucci (n : ℕ) (l L : ℝ)
    (hbase : ∀ R : ℝ, 0 < R → ∃ d M : ℝ, 0 < d ∧ 0 < M ∧
      ∀ u : Point n → ℝ, ContinuousOn u (closedBall 0 (2 * R)) →
        ordinary_subsolution (pucci L l) (ball 0 (2 * R)) (-u) →
        (∀ x ∈ closedBall (0 : Point n) (2 * R), 0 ≤ u x) →
        ∀ x₀ ∈ closedBall (0 : Point n) (R / 2), u x₀ ≤ 1 →
          d ≤ volume.real (ball (0 : Point n) 1 ∩ {x | u x ≤ M})) :
    let R := 8 * ((n : ℝ) + 1)
    ∃ M D : ℝ, 2 ≤ M ∧ 0 < D ∧
      ∀ (z : Point n) (r : ℝ), 0 < r → ∀ u : Point n → ℝ,
        ContinuousOn u (closedBall z (r * (2 * R))) →
        ordinary_subsolution (pucci L l) (ball z (r * (2 * R))) (-u) →
        (∀ x ∈ closedBall z (r * (2 * R)), 0 ≤ u x) →
        ∀ t : ℝ, 0 < t → ∀ x₀ ∈ closedBall z (r * (R / 2)), u x₀ ≤ t →
          r ^ n * volume.real (closedBall (0 : Point n) (R / 2)) ≤
            D * volume.real (ball z (r * 1) ∩ {x | u x ≤ M * t}) := by
  intro R
  have hR : 0 < R := by dsimp only [R]; positivity
  obtain ⟨d, M, hd, _, hmass⟩ := hbase R hR
  let B := volume.real (closedBall (0 : Point n) (R / 2))
  have hB : 0 < B := ENNReal.toReal_pos
    (measure_closedBall_pos volume 0 (half_pos hR)).ne' measure_closedBall_lt_top.ne
  let D := B / d
  have hD : 0 < D := div_pos hB hd
  refine ⟨max 2 M, D, le_max_left _ _, hD, ?_⟩
  intro z r hr u hu hsub hnonneg t ht x₀ hx₀ hsmall
  let T := fun y : Point n => z + r • y
  have hT : Continuous T := continuous_const.add (continuous_id.const_smul r)
  have hdist (y : Point n) : dist (T y) z = r * ‖y‖ := by
    dsimp only [T]
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have hclosed : MapsTo T (closedBall 0 (2 * R)) (closedBall z (r * (2 * R))) := by
    intro y hy
    rw [mem_closedBall, hdist]
    rw [mem_closedBall, dist_zero_right] at hy
    exact mul_le_mul_of_nonneg_left hy hr.le
  have hopen : MapsTo T (ball 0 (2 * R)) (ball z (r * (2 * R))) := by
    intro y hy
    rw [mem_ball, hdist]
    rw [mem_ball, dist_zero_right] at hy
    exact mul_lt_mul_of_pos_left hy hr
  let v : Point n → ℝ := fun y => t⁻¹ * u (T y)
  have hv : ContinuousOn v (closedBall 0 (2 * R)) :=
    continuousOn_const.mul (hu.comp hT.continuousOn hclosed)
  have hvsub : ordinary_subsolution (pucci L l) (ball 0 (2 * R)) (-v) := by
    simpa only [add_zero] using pucci_subsolution_similarity l L u _ _ z r t⁻¹ 0
      hsub isOpen_ball hr (inv_pos.mpr ht) hopen
  let y₀ := r⁻¹ • (x₀ - z)
  have hTy₀ : T y₀ = x₀ := by
    dsimp only [T, y₀]
    rw [smul_inv_smul₀ hr.ne', add_sub_cancel]
  have hy₀ : y₀ ∈ closedBall (0 : Point n) (R / 2) := by
    rw [mem_closedBall, ← hTy₀, hdist] at hx₀
    rw [mem_closedBall, dist_zero_right]
    exact (mul_le_mul_iff_right₀ hr).mp hx₀
  have hvs : v y₀ ≤ 1 := by
    dsimp only [v]
    rw [hTy₀]
    exact inv_mul_le_one_of_le₀ hsmall ht.le
  let S := ball (0 : Point n) 1 ∩ {y | v y ≤ M}
  have hlow : d ≤ volume.real S := hmass v hv hvsub
    (fun _ hy => mul_nonneg (inv_nonneg.mpr ht.le) (hnonneg _ (hclosed hy))) y₀ hy₀ hvs
  have hsubset : Set.image T S ⊆ ball z (r * 1) ∩ {x | u x ≤ max 2 M * t} := by
    rintro _ ⟨y, hy, rfl⟩
    constructor
    · rw [mem_ball, hdist]
      have hyb := mem_ball.mp hy.1
      rw [dist_zero_right] at hyb
      exact mul_lt_mul_of_pos_left hyb hr
    · have hval := (inv_mul_le_iff₀ ht).mp (show t⁻¹ * u (T y) ≤ M from hy.2)
      rw [mul_comm t M] at hval
      exact hval.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ht.le)
  have hmeasure : r ^ n * volume.real S ≤ volume.real (ball z (r * 1) ∩ {x | u x ≤ max 2 M * t}) := by
    rw [← volume_real_image_const_add_smul z hr.le]
    exact measureReal_mono hsubset (measure_mono inter_subset_left |>.trans_lt measure_ball_lt_top).ne
  calc
    r ^ n * B = D * (r ^ n * d) := by
      rw [mul_left_comm D, show D * d = B from div_mul_cancel₀ _ hd.ne']
    _ ≤ D * (r ^ n * volume.real S) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlow (pow_nonneg hr.le n)) hD.le
    _ ≤ _ := mul_le_mul_of_nonneg_left hmeasure hD.le

end EndpointFN.Foundation

end
