/-
Copyright (c) 2026 PDEAtlas Team. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: PDEAtlas Team

Adapted from PDEAtlas revision 5300436219a68f880bcf0f57e45d7e4ad179e660.
actual shifted-viscosity sublevel estimate and test restriction replace classical
coefficient hypotheses; proved double-buffer containment in ambient 32(n+1).
Registered Euclidean carrier and literal coordinate-box volume transport retained.
-/
/-
Copyright (c) 2026 PDEAtlas Team. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: PDEAtlas Team

Adapted from PDEAtlas revision 5300436219a68f880bcf0f57e45d7e4ad179e660.
actual shifted-viscosity cube density replaces classical coefficient hypotheses;
continuity on the original open ball supplies closed-box continuity. The doubled
PDE buffer uses the ambient radius 32(n+1).
-/
/-
EndpointFN adaptation. See NOTICE.md for provenance.
The scaled sublevel estimate is an explicit hypothesis at a fixed radius.
The two signs are separate hypotheses. Only open-set restriction is required
of the predicate, since the iteration begins at an arbitrary positive level.
-/

module

public import EndpointFN.Foundation.CubeGeometry
import EndpointFN.Foundation.SuperlevelDecay
import EndpointFN.Foundation.SublevelMeasureComplement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Range reduction from scaled sublevel estimates

A fixed sublevel fraction on cubes implies geometric decay of the superlevel
volumes. Starting that iteration at a small level θ lets us compare the two
halves of the unit range without rescaling the predicate.
-/

public section

open Set Metric MeasureTheory BoxIntegral BoxIntegral.Prepartition

namespace EndpointFN.Foundation

private theorem continuousOn_centeredUnitBox {n : ℕ} {u : Point n → ℝ}
    (hu : ContinuousOn u (ball 0 (32 * ((n : ℝ) + 1)))) :
    ContinuousOn (fun x : Fin n → ℝ => u (WithLp.toLp 2 x)) (centeredUnitBox n).Icc := by
  intro x hx
  have hnorm := norm_le_of_mem_centeredUnitBox (x := WithLp.toLp 2 x) hx
  have hinside : WithLp.toLp 2 x ∈ ball (0 : Point n) (32 * ((n : ℝ) + 1)) := by
    rw [mem_ball, dist_zero_right]
    linarith only [hnorm, Nat.cast_nonneg (α := ℝ) n]
  exact ((hu.continuousAt (isOpen_ball.mem_nhds hinside)).comp
    (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).continuousAt).continuousWithinAt

variable {n : ℕ} (hn : 2 ≤ n) (P : (Point n → ℝ) → Set (Point n) → Prop)
    (hmono : ∀ u U V, P u U → IsOpen V → V ⊆ U → P u V)
    (hscaled :
      let R := 8 * ((n : ℝ) + 1)
      ∃ M D : ℝ, 2 ≤ M ∧ 0 < D ∧
        ∀ (z : Point n) (r : ℝ), 0 < r → ∀ u : Point n → ℝ,
          ContinuousOn u (closedBall z (r * (2 * R))) →
          P u (ball z (r * (2 * R))) →
          (∀ x ∈ closedBall z (r * (2 * R)), 0 ≤ u x) →
          ∀ t : ℝ, 0 < t → ∀ x₀ ∈ closedBall z (r * (R / 2)), u x₀ ≤ t →
            r ^ n * volume.real (closedBall (0 : Point n) (R / 2)) ≤
              D * volume.real (ball z (r * 1) ∩ {x | u x ≤ M * t}))

include hn hmono hscaled

/-- Convert the scaled sublevel estimate into a lower fraction on each cube. -/
theorem exists_cube_sublevel_fraction_of_scaled_sublevel :
    ∃ M η : ℝ, 2 ≤ M ∧ 0 < η ∧ η ≤ 1 / 2 ∧
      ∀ u : Point n → ℝ,
        ContinuousOn u (ball (0 : Point n) (32 * ((n : ℝ) + 1))) →
        P u (ball (0 : Point n) (32 * ((n : ℝ) + 1))) →
        (∀ x ∈ ball (0 : Point n) (32 * ((n : ℝ) + 1)), 0 ≤ u x) →
        ∀ I : Box (Fin n), I ≤ centeredUnitBox n →
        ∀ r : ℝ, 0 < r → r ≤ 1 → (∀ i, I.upper i - I.lower i = 2 * r) →
        ∀ t : ℝ, 0 < t →
        ∀ x₀ ∈ closedBall (euclideanBoxCenter I) (r * (4 * ((n : ℝ) + 1))),
          u x₀ ≤ t →
          η * volume.real (I : Set (Fin n → ℝ)) ≤
            (volume.restrict {x : Fin n → ℝ | u (WithLp.toLp 2 x) ≤ M * t}).real I := by
  let R : ℝ := 8 * ((n : ℝ) + 1)
  have hR : 0 < R := by dsimp only [R]; positivity
  obtain ⟨M, D, hM, hD, hbound⟩ := hscaled
  let A : ℝ := volume.real (closedBall (0 : Point n) (R / 2))
  have hA : 0 < A := ENNReal.toReal_pos
    (measure_closedBall_pos volume 0 (half_pos hR)).ne' measure_closedBall_lt_top.ne
  let η : ℝ := min (1 / 2) (A / (D * 2 ^ n))
  have hη : 0 < η := lt_min (by norm_num) (div_pos hA (mul_pos hD (by positivity)))
  refine ⟨M, η, hM, hη, min_le_left _ _, ?_⟩
  intro u hu hsuper hnonneg I hI r hr hr₁ hside t ht x₀ hx₀ hsmall
  let z : Point n := euclideanBoxCenter I
  have hinside : closedBall z (r * (2 * R)) ⊆
      ball (0 : Point n) (32 * ((n : ℝ) + 1)) := by
    intro x hx
    have hc : ‖z‖ ≤ (n : ℝ) + 1 := norm_le_of_mem_centeredUnitBox
      ((Box.le_iff_Icc.mp hI) (euclideanBoxCenter_mem_Icc I))
    have hd : dist x z ≤ r * (2 * R) := hx
    have hs : ‖x‖ ≤ dist x z + ‖z‖ := by
      simpa only [dist_zero_right] using dist_triangle x z 0
    have hr' := mul_le_mul_of_nonneg_right hr₁ (show 0 ≤ 2 * R by positivity)
    rw [mem_ball, dist_zero_right]
    dsimp only [R] at hd hr'
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith only [hc, hd, hs, hr', hn']
  have hinsideOpen : ball z (r * (2 * R)) ⊆
      ball (0 : Point n) (32 * ((n : ℝ) + 1)) :=
    ball_subset_closedBall.trans hinside
  have hsolsmall := hmono u _ _ hsuper isOpen_ball hinsideOpen
  have hx₀' : x₀ ∈ closedBall z (r * (R / 2)) := by
    rw [show R / 2 = 4 * ((n : ℝ) + 1) by dsimp only [R]; ring]
    exact hx₀
  have h := hbound z r hr u (hu.mono hinside) hsolsmall
    (fun x hx => hnonneg x (hinside hx)) t ht x₀ hx₀' hsmall
  simp only [mul_one] at h
  let S : Set (Fin n → ℝ) := (I : Set (Fin n → ℝ)) ∩
    {x | u (WithLp.toLp 2 x) ≤ M * t}
  have hsubset : ball z r ∩ {x | u x ≤ M * t} ⊆
      WithLp.ofLp ⁻¹' S := by
    intro x hx
    refine ⟨ball_euclideanBoxCenter_subset I hside hx.1, ?_⟩
    simpa only [Set.mem_ofPred_eq, WithLp.toLp_ofLp] using hx.2
  have hvolume : volume.real (ball z r ∩ {x | u x ≤ M * t}) ≤ volume.real S := by
    rw [← volume_real_preimage_ofLp S]
    refine measureReal_mono hsubset ?_
    rw [volume_preimage_ofLp]
    exact (measure_mono inter_subset_left |>.trans_lt (I.measure_coe_lt_top volume)).ne
  have hmass : r ^ n * A ≤ D * volume.real S :=
    h.trans (mul_le_mul_of_nonneg_left hvolume hD.le)
  have hηbound : η * (D * 2 ^ n) ≤ A :=
    (le_div_iff₀ (mul_pos hD (by positivity))).mp (min_le_right _ _)
  have hscale : D * (η * (2 * r) ^ n) ≤ r ^ n * A := by
    calc
      D * (η * (2 * r) ^ n) = r ^ n * (η * (D * 2 ^ n)) := by rw [mul_pow]; ring
      _ ≤ r ^ n * A := mul_le_mul_of_nonneg_left hηbound (pow_nonneg hr.le n)
  rw [volume_real_box_of_side I hside, measureReal_restrict_apply I.measurableSet_coe]
  exact (mul_le_mul_iff_right₀ hD).mp (hscale.trans hmass)

/-- Geometric decay above an arbitrary positive starting level τ. -/
theorem exists_superlevel_decay_of_scaled_sublevel :
    ∃ M δ : ℝ, 2 ≤ M ∧ 0 < δ ∧ δ < 1 ∧
      ∀ u : Point n → ℝ,
        ContinuousOn u (ball (0 : Point n) (32 * ((n : ℝ) + 1))) →
        P u (ball (0 : Point n) (32 * ((n : ℝ) + 1))) →
        (∀ x ∈ ball (0 : Point n) (32 * ((n : ℝ) + 1)), 0 ≤ u x) →
        ∀ x₀ : Point n, WithLp.ofLp x₀ ∈ (centeredUnitBox n).Icc → ∀ τ : ℝ, 0 < τ → u x₀ ≤ τ →
        ∀ k : ℕ,
          (volume.restrict {x : Fin n → ℝ | M ^ k * τ < u (WithLp.toLp 2 x)}).real
              (centeredUnitBox n) ≤
            δ ^ k * volume.real (centeredUnitBox n : Set (Fin n → ℝ)) := by
  obtain ⟨M, η, hM, hη, hηhalf, hdensity⟩ :=
    exists_cube_sublevel_fraction_of_scaled_sublevel hn P hmono hscaled
  let δ := 1 - η
  have hδ : 0 < δ := by dsimp only [δ]; linarith only [hηhalf, hη]
  have hδ₁ : δ < 1 := by dsimp only [δ]; linarith only [hηhalf, hη]
  refine ⟨M, δ, hM, hδ, hδ₁, ?_⟩
  intro u hu hsuper hnonneg x₀ hx₀ τ hτ hsmall
  let I := centeredUnitBox n
  let v := fun x : Fin n → ℝ ↦ u (WithLp.toLp 2 x)
  let cube := fun J : Box (Fin n) ↦
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ i, J.upper i - J.lower i = 2 * r
  have hcont (J : Box (Fin n)) (hJ : J ≤ I) : ContinuousOn v J.Icc :=
    (continuousOn_centeredUnitBox hu).mono (Box.le_iff_Icc.mp hJ)
  have hsplit : ∀ J ≤ I, cube J → ∀ Q ∈ splitCenter J, cube Q := by
    rintro J _ ⟨r, hr, hr₁, hside⟩ Q hQ
    refine ⟨r / 2, half_pos hr, by linarith only [hr₁], ?_⟩
    intro i
    rw [upper_sub_lower_of_mem_splitCenter hQ, hside i]
    ring
  have hparent : ∀ t : ℝ, τ ≤ t → ∀ J ≤ I, cube J → ∀ Q ∈ splitCenter J,
      δ * volume.real (Q : Set (Fin n → ℝ)) < (volume.restrict {x | M * t < v x}).real Q →
        (J : Set (Fin n → ℝ)) ⊆ {x | t < v x} := by
    rintro t ht J hJ ⟨r, hr, hr₁, hside⟩ Q hQ hdense x hx
    change t < u (WithLp.toLp 2 x)
    by_contra hnot
    have hQJ : Q ≤ J := (splitCenter J).le_of_mem hQ
    have hQI := hQJ.trans hJ
    have hQside (i : Fin n) : Q.upper i - Q.lower i = 2 * (r / 2) := by
      rw [upper_sub_lower_of_mem_splitCenter hQ, hside i]
      ring
    have hxball : WithLp.toLp 2 x ∈
        closedBall (euclideanBoxCenter Q) ((r / 2) * (4 * ((n : ℝ) + 1))) := by
      rw [mem_closedBall, dist_eq_norm]
      have hgeom := norm_sub_euclideanBoxCenter_le_of_mem_parent hQJ (half_pos hr).le
        (fun i ↦ by rw [hside i]; ring)
        (x := WithLp.toLp 2 x) (Box.coe_subset_Icc hx)
      convert hgeom using 1
      ring
    have hlo := hdensity u hu hsuper hnonneg Q hQI
      (r / 2) (half_pos hr) (by linarith only [hr₁]) hQside t (hτ.trans_le ht)
      (WithLp.toLp 2 x) hxball (le_of_not_gt hnot)
    have hhi := measure_restrict_superlevel_le_of_sublevel volume Q (hcont Q hQI) (M * t) η hlo
    exact (not_lt_of_ge hhi) hdense
  have hPI : cube I := ⟨1, zero_lt_one, le_rfl, fun _ ↦ by norm_num [I, centeredUnitBox]⟩
  have hxball : x₀ ∈ closedBall (euclideanBoxCenter I) (1 * (4 * ((n : ℝ) + 1))) := by
    rw [euclideanBoxCenter_centeredUnitBox, mem_closedBall, dist_zero_right]
    have hnorm := norm_le_of_mem_centeredUnitBox hx₀
    linarith only [hnorm, Nat.cast_nonneg (α := ℝ) n]
  have hlo := hdensity u hu hsuper hnonneg I le_rfl 1
    zero_lt_one le_rfl (fun _ ↦ by norm_num [I, centeredUnitBox]) τ hτ x₀ hxball hsmall
  have hinitial := measure_restrict_superlevel_le_of_sublevel volume I (hcont I le_rfl) (M * τ) η hlo
  exact measure_superlevel_pow_le volume I (hcont I le_rfl) (by linarith only [hM]) hδ.le hτ
    cube hPI hsplit hparent hinitial

/-- For a function and its complement satisfying the same sublevel bounds, one
end of the unit interval is uniformly excluded on the closed half ball. -/
theorem exists_uniform_range_gain_of_scaled_sublevel :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      ∀ u : Point n → ℝ,
        ContinuousOn u (ball 0 (32 * ((n : ℝ) + 1))) →
        P u (ball 0 (32 * ((n : ℝ) + 1))) →
        P (fun x => 1 - u x) (ball 0 (32 * ((n : ℝ) + 1))) →
        (∀ x ∈ ball (0 : Point n) (32 * ((n : ℝ) + 1)),
          0 ≤ u x ∧ u x ≤ 1) →
        (∀ x ∈ closedBall (0 : Point n) (1 / 2), θ ≤ u x) ∨
          (∀ x ∈ closedBall (0 : Point n) (1 / 2), u x ≤ 1 - θ) := by
  obtain ⟨M, δ, hM, hδ, hδ₁, hdecay⟩ :=
    exists_superlevel_decay_of_scaled_sublevel hn P hmono hscaled
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hδ₁
  have hMk : 1 ≤ M ^ k := one_le_pow₀ (by linarith only [hM])
  have hMk₀ : 0 < M ^ k := zero_lt_one.trans_le hMk
  let θ := 1 / (4 * M ^ k)
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  have hθ₁ : θ < 1 := by
    dsimp only [θ]
    rw [div_lt_one (by positivity)]
    linarith only [hMk]
  have hθM : θ * M ^ k = 1 / 4 := by dsimp only [θ]; field_simp
  let I := centeredUnitBox n
  have hV : 0 < volume.real (I : Set (Fin n → ℝ)) := by
    rw [volume_real_box_of_side I (r := 1) (fun _ => by norm_num [I, centeredUnitBox])]
    positivity
  have hmass_mono (S T : Set (Fin n → ℝ)) (hST : S ⊆ T) :
      (volume.restrict S).real I ≤ (volume.restrict T).real I := by
    rw [measureReal_restrict_apply I.measurableSet_coe,
      measureReal_restrict_apply I.measurableSet_coe]
    exact measureReal_mono (inter_subset_inter_right _ hST)
      (measure_ne_top_of_subset inter_subset_left (I.measure_coe_lt_top volume).ne)
  have hgain (w : Point n → ℝ)
      (hw : ContinuousOn w (ball (0 : Point n) (32 * ((n : ℝ) + 1))))
      (hs : P w (ball (0 : Point n) (32 * ((n : ℝ) + 1))))
      (hpos : ∀ x ∈ ball (0 : Point n) (32 * ((n : ℝ) + 1)), 0 ≤ w x)
      (hmass : volume.real (I : Set (Fin n → ℝ)) / 2 ≤
        (volume.restrict {x : Fin n → ℝ | 1 / 4 < w (WithLp.toLp 2 x)}).real I) :
      ∀ x : Point n, WithLp.ofLp x ∈ I.Icc → θ < w x := by
    intro x hx
    by_contra hnot
    have hd := hdecay w hw hs hpos x hx θ hθ (le_of_not_gt hnot) k
    rw [mul_comm (M ^ k) θ, hθM] at hd
    have hstrict := mul_lt_mul_of_pos_right hk hV
    change (volume.restrict {y : Fin n → ℝ | 1 / 4 < w (WithLp.toLp 2 y)}).real I ≤
      δ ^ k * volume.real (I : Set (Fin n → ℝ)) at hd
    linarith only [hmass, hd, hstrict]
  refine ⟨θ, hθ, hθ₁, ?_⟩
  intro u hu hPu hPc hrange
  have hcont := continuousOn_centeredUnitBox hu
  have hhalf (x : Point n) (hx : x ∈ closedBall (0 : Point n) (1 / 2)) :
      WithLp.ofLp x ∈ I.Icc := by
    have hxnorm : ‖x‖ ≤ 1 / 2 := by simpa only [mem_closedBall, dist_zero_right] using hx
    have hcoord (i : Fin n) : |x i| ≤ 1 / 2 := by
      exact (PiLp.norm_apply_le x i).trans hxnorm
    constructor <;> intro i
    · have hi := (abs_le.mp (hcoord i)).1
      change (-1 : ℝ) ≤ x i
      linarith only [hi]
    · have hi := (abs_le.mp (hcoord i)).2
      change x i ≤ (1 : ℝ)
      linarith only [hi]
  have hpartition := measure_restrict_sublevel_add_superlevel volume I hcont (1 / 2)
  by_cases hhi : volume.real (I : Set (Fin n → ℝ)) / 2 ≤
      (volume.restrict {x : Fin n → ℝ | 1 / 2 < u (WithLp.toLp 2 x)}).real I
  · left
    have hmass : volume.real (I : Set (Fin n → ℝ)) / 2 ≤
        (volume.restrict {x : Fin n → ℝ | 1 / 4 < u (WithLp.toLp 2 x)}).real I :=
      hhi.trans (hmass_mono _ _ (fun y hy => by
        change (1 / 2 : ℝ) < u (WithLp.toLp 2 y) at hy
        change (1 / 4 : ℝ) < u (WithLp.toLp 2 y)
        linarith only [hy]))
    exact fun x hx => (hgain u hu hPu (fun y hy => (hrange y hy).1) hmass x (hhalf x hx)).le
  · right
    have hlo : volume.real (I : Set (Fin n → ℝ)) / 2 ≤
        (volume.restrict {x : Fin n → ℝ | u (WithLp.toLp 2 x) ≤ 1 / 2}).real I := by
      linarith only [hpartition, not_le.mp hhi]
    have hmass : volume.real (I : Set (Fin n → ℝ)) / 2 ≤
        (volume.restrict {x : Fin n → ℝ | 1 / 4 < 1 - u (WithLp.toLp 2 x)}).real I :=
      hlo.trans (hmass_mono _ _ (fun y hy => by
        change u (WithLp.toLp 2 y) ≤ (1 / 2 : ℝ) at hy
        change (1 / 4 : ℝ) < 1 - u (WithLp.toLp 2 y)
        linarith only [hy]))
    intro x hx
    have H := hgain (fun y => 1 - u y) (continuousOn_const.sub hu) hPc
      (fun y hy => sub_nonneg.mpr (hrange y hy).2) hmass x (hhalf x hx)
    linarith only [H]

end EndpointFN.Foundation

end
