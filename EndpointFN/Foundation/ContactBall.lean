module

public import EndpointFN.Foundation.ContactSubset
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Contact estimates at arbitrary points of a closed ball

Normalize by the excess over the boundary bound at the chosen point. The
resulting small slopes only touch at points where the excess is positive.
The volume estimate uses the original slope map.
-/

public section

open Set Metric MeasureTheory
open scoped RealInnerProductSpace NNReal ENNReal

namespace EndpointFN.Foundation

variable {n : ℕ} {x z : Point n} {W : Point n → ℝ} {P : Point n → Point n}
  {r A b k : ℝ}

/-- A positive excess anywhere in a closed ball produces a compact set of
interior contacts strictly above the boundary bound. -/
theorem exists_compact_contact_set_above (hr : 0 < r) (hA : 0 ≤ A)
    (hc : ContinuousOn W (closedBall x r))
    (hl : ∀ y ∈ closedBall x r, ∀ t ∈ closedBall x r,
      W y + ⟪P y, t - y⟫ - A * ‖t - y‖ ^ 2 ≤ W t)
    (hb : ∀ y ∈ sphere x r, W y ≤ b) (hz : z ∈ closedBall x r) (hm : b < W z) :
    ∃ S : Set (Point n), IsCompact S ∧ MeasurableSet S ∧ S ⊆ ball x r ∧
      (∀ y ∈ S, b < W y ∧ ∀ t ∈ closedBall x r, W t ≤ W y + ⟪P y, t - y⟫) ∧
      ball 0 ((W z - b) / (4 * r)) ⊆ Set.image P S ∧
      ∃ L : ℝ≥0, LipschitzOnWith L P S := by
  let m := W z - b
  have hmp : 0 < m := sub_pos.mpr hm
  have hmi := inv_pos.mpr hmp
  let V := fun y => m⁻¹ * (W y - b)
  let Q := fun y => m⁻¹ • P y
  have hV : ContinuousOn V (closedBall x r) :=
    continuousOn_const.mul (hc.sub continuousOn_const)
  have hVl : ∀ y ∈ closedBall x r, ∀ t ∈ closedBall x r,
      V y + ⟪Q y, t - y⟫ - m⁻¹ * A * ‖t - y‖ ^ 2 ≤ V t := by
    intro y hy t ht
    unfold V Q
    rw [real_inner_smul_left]
    linarith only [mul_le_mul_of_nonneg_left (hl y hy t ht) hmi.le]
  have hVb : ∀ y ∈ sphere x r, V y ≤ 0 :=
    fun y hy => mul_nonpos_of_nonneg_of_nonpos hmi.le (sub_nonpos.mpr (hb y hy))
  have hVz : 1 ≤ V z := (inv_mul_cancel₀ hmp.ne').symm.le
  obtain ⟨S, hS, hSm, hsub, hu, hcover, L, hlip⟩ :=
    exists_compact_positive_contact_set hr (mul_nonneg hmi.le hA) hV hVl hVb hz hVz
  refine ⟨S, hS, hSm, hsub, ?_, ?_, ‖m‖₊ * L, ?_⟩
  · intro y hy
    obtain ⟨hpos, hupp⟩ := hu y hy
    constructor
    · by_contra! hle
      have hle' : V y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hmi.le (sub_nonpos.mpr hle)
      linarith only [hle', hpos]
    intro t ht
    have he := hupp t ht
    unfold V Q at he
    rw [real_inner_smul_left] at he
    apply le_of_mul_le_mul_left _ hmi
    linarith only [he]
  · intro p hp
    have hsmall : m⁻¹ • p ∈ ball (0 : Point n) (1 / (4 * r)) := by
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hmi.le,
        inv_mul_lt_iff₀ hmp, ← mul_div_assoc, mul_one]
      simpa only [mem_ball, dist_zero_right] using hp
    obtain ⟨y, hy, he⟩ := hcover hsmall
    exact ⟨y, hy, (smul_right_injective _ hmi.ne') he⟩
  · simpa only [Function.comp_def, Q, smul_inv_smul₀ hmp.ne'] using
      (lipschitzWith_smul m).comp_lipschitzOnWith hlip

/-- An ABP estimate uniform in the center, radius, and lower support constant.
The determinant need only be controlled at contacts above the boundary bound. -/
theorem exists_contact_bound_closedBall (hn : 0 < n) (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Point n) (r : ℝ) (W : Point n → ℝ)
      (P : Point n → Point n) (A b : ℝ) (G : Point n → ℝ),
      0 < r → 0 ≤ A → ContinuousOn W (closedBall x r) →
      (∀ y ∈ closedBall x r, ∀ t ∈ closedBall x r,
        W y + ⟪P y, t - y⟫ - A * ‖t - y‖ ^ 2 ≤ W t) →
      (∀ y ∈ sphere x r, W y ≤ b) → ContinuousOn G (closedBall x r) →
      (∀ᵐ y ∂volume.restrict (ball x r),
        (b < W y ∧ ∀ t ∈ closedBall x r, W t ≤ W y + ⟪P y, t - y⟫) →
          DifferentiableAt ℝ P y ∧ |(fderiv ℝ P y).det| ≤ (k * max (G y) 0) ^ n) →
      ∀ z ∈ closedBall x r, W z ≤ b + C * r * (eLpNorm (fun y => max (G y) 0)
        (ENNReal.ofReal (n : ℝ)) (volume.restrict (ball x r))).toReal := by
  let V := (volume (ball (0 : Point n) 1)).toReal ^ (n : ℝ)⁻¹
  have hV : 0 < V := Real.rpow_pos_of_pos
    (ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne) _
  refine ⟨4 * k / V, by positivity, ?_⟩
  intro x r W P A b G hr hA hc hl hb hG hd z hz
  rcases le_or_gt (W z) b with h | hm
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨S, _, hS, hsub, hu, hcover, L, hlip⟩ :=
    exists_compact_contact_set_above hr hA hc hl hb hz hm
  let N := (eLpNorm (fun y => max (G y) 0) (ENNReal.ofReal (n : ℝ))
    (volume.restrict (ball x r))).toReal
  have hr' : 0 < 4 * r := by positivity
  have hrad : (W z - b) / (4 * r) * V ≤ k * N :=
    contact_radius_le_of_ae_det_le hn hk.le hr (div_pos (sub_pos.mpr hm) hr')
      hS hsub hcover hlip hG (hd.mono fun y hy hyS => hy (hu y hyS))
  apply sub_le_iff_le_add'.mp
  calc
    W z - b ≤ (k * N / V) * (4 * r) :=
      (div_le_iff₀ hr').mp ((le_div_iff₀ hV).mpr hrad)
    _ = 4 * k / V * r * N := by ring

end EndpointFN.Foundation

end
