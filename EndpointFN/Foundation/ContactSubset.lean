module

public import EndpointFN.Foundation.ContactVolume
import Mathlib.Tactic.Linarith

/-!
# Lower volume bound from positive affine contacts

A value of at least one at any point of the inner half ball forces a ball of
small slopes to have contacts of height at least one half. When the Jacobian
of the slope map vanishes off a measurable set, the image estimate gives a
positive lower volume bound for that set.
-/

public section

open Set Metric MeasureTheory
open scoped RealInnerProductSpace NNReal ENNReal

namespace EndpointFN.Foundation

variable {n : ℕ} {x x₀ : Point n} {W : Point n → ℝ} {P : Point n → Point n}
  {r A k : ℝ} {K F S T : Set (Point n)}

/-- Contact points obtained from a compact family of slopes form a compact set. -/
theorem isCompact_setOf_exists_upper_contact (hK : IsCompact K) (hF : IsCompact F)
    (hc : ContinuousOn W K) :
    IsCompact {y | y ∈ K ∧ ∃ p ∈ F, ∀ z ∈ K, W z ≤ W y + ⟪p, z - y⟫} := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : CompactSpace F := isCompact_iff_compactSpace.mp hF
  let D := {w : K × F | ∀ z : K, W z ≤ W w.1 + ⟪w.2.val, z.val - w.1.val⟫}
  have hfst : Continuous (fun w : K × F => w.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hsnd : Continuous (fun w : K × F => w.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hD : IsClosed D := by
    unfold D
    rw [ofPred_forall]
    apply isClosed_iInter
    intro z
    exact isClosed_le continuous_const
      ((hc.domRestrict.comp continuous_fst).add (hsnd.inner (continuous_const.sub hfst)))
  have hEq : {y | y ∈ K ∧ ∃ p ∈ F, ∀ z ∈ K, W z ≤ W y + ⟪p, z - y⟫} =
      Set.image (fun w : K × F => w.1.val) D := by
    ext y
    constructor
    · rintro ⟨hy, p, hp, h⟩
      exact ⟨(⟨y, hy⟩, ⟨p, hp⟩), fun z => h z.val z.property, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.1.property, w.2.val, w.2.property, fun z hz => hw ⟨z, hz⟩⟩
  rw [hEq]
  exact hD.isCompact.image hfst

/-- A large value anywhere in the closed ball forces small slopes to have positive
interior contacts. No lower bound at the center is required. -/
theorem exists_compact_positive_contact_set (hr : 0 < r) (hA : 0 ≤ A)
    (hc : ContinuousOn W (closedBall x r))
    (hl : ∀ y ∈ closedBall x r, ∀ z ∈ closedBall x r,
      W y + ⟪P y, z - y⟫ - A * ‖z - y‖ ^ 2 ≤ W z)
    (hb : ∀ y ∈ sphere x r, W y ≤ 0) (hx₀ : x₀ ∈ closedBall x r) (hm : 1 ≤ W x₀) :
    ∃ S : Set (Point n), IsCompact S ∧ MeasurableSet S ∧ S ⊆ ball x r ∧
      (∀ y ∈ S, 1 / 2 ≤ W y ∧ ∀ z ∈ closedBall x r, W z ≤ W y + ⟪P y, z - y⟫) ∧
      ball 0 (1 / (4 * r)) ⊆ Set.image P S ∧
      ∃ L : ℝ≥0, LipschitzOnWith L P S := by
  let D := 1 / (4 * r)
  let K := closedBall x r
  let F := closedBall (0 : Point n) D
  let S := {y | y ∈ K ∧ ∃ p ∈ F, ∀ z ∈ K, W z ≤ W y + ⟪p, z - y⟫}
  have hS : IsCompact S := isCompact_setOf_exists_upper_contact
    (isCompact_closedBall _ _) (isCompact_closedBall _ _) hc
  have hpair {y p : Point n} (hy : y ∈ K) (hp : p ∈ F)
      (hu : ∀ z ∈ K, W z ≤ W y + ⟪p, z - y⟫) :
      1 / 2 ≤ W y ∧ y ∈ ball x r ∧ P y = p := by
    have hd : ‖x₀ - y‖ ≤ 2 * r := by
      rw [← dist_eq_norm, two_mul]
      exact (dist_triangle_right x₀ y x).trans
        (add_le_add (mem_closedBall.mp hx₀) (mem_closedBall.mp hy))
    have hp' : ‖p‖ ≤ 1 / (4 * r) := by
      simpa only [F, D, mem_closedBall, dist_zero_right] using hp
    have hi := (le_abs_self _).trans ((abs_real_inner_le_norm p (x₀ - y)).trans
      (mul_le_mul_of_nonneg_left hd (norm_nonneg _)))
    rw [le_div_iff₀ (by positivity)] at hp'
    have hhalf : 1 / 2 ≤ W y := by
      linarith only [hu x₀ hx₀, hm, hi, hp']
    have hinside : y ∈ ball x r := by
      apply mem_ball.mpr
      refine lt_of_le_of_ne (mem_closedBall.mp hy) ?_
      intro he
      exact (not_lt_of_ge (hb y (mem_sphere.mpr he)))
        ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hhalf)
    have hK := Filter.mem_of_superset (isOpen_ball.mem_nhds hinside) ball_subset_closedBall
    exact ⟨hhalf, hinside, eq_of_lower_quadratic_upper_affine hA hK (hl y hy) hu⟩
  have hmem (y : Point n) (hy : y ∈ S) :
      1 / 2 ≤ W y ∧ y ∈ ball x r ∧ P y ∈ F ∧ ∀ z ∈ K, W z ≤ W y + ⟪P y, z - y⟫ := by
    obtain ⟨hyk, p, hp, hu⟩ := hy
    obtain ⟨hhalf, hin, heq⟩ := hpair hyk hp hu
    rw [heq]
    exact ⟨hhalf, hin, hp, hu⟩
  have hsub : S ⊆ ball x r := fun y hy => (hmem y hy).2.1
  have hu (y : Point n) (hy : y ∈ S) := (hmem y hy).2.2.2
  refine ⟨S, hS, hS.measurableSet, hsub, fun y hy => ⟨(hmem y hy).1, hu y hy⟩, ?_, ?_⟩
  · intro p hp
    have hcont : ContinuousOn (fun y => W y - ⟪p, y⟫) K :=
      hc.sub (continuous_const.inner continuous_id).continuousOn
    obtain ⟨y, hy, hmax⟩ := (isCompact_closedBall x r).exists_isMaxOn ⟨x₀, hx₀⟩ hcont
    have hupper (z : Point n) (hz : z ∈ K) : W z ≤ W y + ⟪p, z - y⟫ := by
      have hle : W z - ⟪p, z⟫ ≤ W y - ⟪p, y⟫ := hmax hz
      rw [inner_sub_right]
      linarith only [hle]
    have hp' : p ∈ F := ball_subset_closedBall hp
    exact ⟨y, ⟨hy, p, hp', hupper⟩, (hpair hy hp' hupper).2.2⟩
  · apply lipschitzOnWith_contact_slope (D := D) hA hS hsub hl hu
    intro y hy
    simpa only [F, mem_closedBall, dist_zero_right] using (hmem y hy).2.2.1

/-- A determinant bound supported on a measurable subset controls the image volume.
The original map only needs to be Lipschitz on the set whose image is estimated. -/
theorem volume_image_le_mul_volume_of_det_eq_zero_off {L : ℝ≥0}
    (hK : MeasurableSet K) (hS : MeasurableSet S) (hsub : S ⊆ K) (hT : MeasurableSet T)
    (hlip : LipschitzOnWith L P S)
    (hd : ∀ᵐ y ∂volume.restrict K, y ∈ S →
      DifferentiableAt ℝ P y ∧ |(fderiv ℝ P y).det| ≤ k ∧
        (y ∉ T → (fderiv ℝ P y).det = 0)) :
    volume (Set.image P S) ≤ ENNReal.ofReal k * volume T := by
  let F := T.indicator (fun _ => k)
  have hdet : ∀ᵐ y ∂volume.restrict K, y ∈ S →
      DifferentiableAt ℝ P y ∧ |(fderiv ℝ P y).det| ≤ F y := by
    filter_upwards [hd] with y hy
    intro hyS
    obtain ⟨hdiff, hbound, hzero⟩ := hy hyS
    refine ⟨hdiff, ?_⟩
    unfold F
    by_cases hyT : y ∈ T
    · rwa [indicator_of_mem hyT]
    · rw [indicator_of_notMem hyT, hzero hyT, abs_zero]
  have hF : (fun y => ENNReal.ofReal (F y)) = T.indicator (fun _ => ENNReal.ofReal k) := by
    ext y
    unfold F
    by_cases hy : y ∈ T
    · rw [indicator_of_mem hy, indicator_of_mem hy]
    · rw [indicator_of_notMem hy, indicator_of_notMem hy, ENNReal.ofReal_zero]
  refine (volume_image_le_lintegral_of_ae_det_le hK hS hsub hlip hdet).trans ?_
  rw [hF]
  exact (setLIntegral_le_lintegral _ _).trans_eq (lintegral_indicator_const hT _)

/-- The volume lower bound depends only on the dimension, radius and determinant
bound. The point with large value can be anywhere in the inner half ball. -/
theorem exists_contact_subset_volume_bound (n : ℕ) (hr : 0 < r) (hk : 0 ≤ k) :
    ∃ d : ℝ, 0 < d ∧ ∀ (x x₀ : Point n) (W : Point n → ℝ) (P : Point n → Point n)
      (A : ℝ) (T : Set (Point n)), 0 ≤ A → ContinuousOn W (closedBall x r) →
      (∀ y ∈ closedBall x r, ∀ z ∈ closedBall x r,
        W y + ⟪P y, z - y⟫ - A * ‖z - y‖ ^ 2 ≤ W z) →
      (∀ y ∈ sphere x r, W y ≤ 0) → x₀ ∈ closedBall x (r / 2) → 1 ≤ W x₀ →
      MeasurableSet T → T ⊆ ball x r →
      (∀ᵐ y ∂volume.restrict (ball x r),
        (0 < W y ∧ ∀ z ∈ closedBall x r, W z ≤ W y + ⟪P y, z - y⟫) →
          DifferentiableAt ℝ P y ∧ |(fderiv ℝ P y).det| ≤ k ∧
            (y ∉ T → (fderiv ℝ P y).det = 0)) →
      d ≤ volume.real T := by
  let V := volume.real (ball (0 : Point n) (1 / (4 * r)))
  have hV : 0 < V := ENNReal.toReal_pos
    (measure_ball_pos volume _ (by positivity)).ne' measure_ball_lt_top.ne
  have hkp : 0 < k + 1 := by positivity
  refine ⟨V / (k + 1), div_pos hV hkp, ?_⟩
  intro x x₀ W P A T hA hc hl hb hx₀ hm hT hTsub hd
  obtain ⟨S, _, hS, hsub, hu, hcover, L, hlip⟩ := exists_compact_positive_contact_set
    hr hA hc hl hb (closedBall_subset_closedBall (half_le_self hr.le) hx₀) hm
  have hvol := (measure_mono hcover).trans
    (volume_image_le_mul_volume_of_det_eq_zero_off measurableSet_ball hS hsub hT hlip
      (hd.mono fun y hy hyS => hy ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans_le (hu y hyS).1,
        (hu y hyS).2⟩))
  have hfin : volume T ≠ ⊤ := (measure_mono hTsub |>.trans_lt measure_ball_lt_top).ne
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hvol
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hk] at hreal
  apply (div_le_iff₀ hkp).mpr
  calc
    V ≤ k * volume.real T := hreal
    _ ≤ (k + 1) * volume.real T :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) measureReal_nonneg
    _ = _ := mul_comm _ _

end EndpointFN.Foundation

end
