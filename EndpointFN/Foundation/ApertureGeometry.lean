module

public import EndpointFN.Foundation.ApertureSet
import EndpointFN.Foundation.ContactSet
import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Slopes on upper quadratic contact sets -/

public section

open Set Filter Metric
open scoped RealInnerProductSpace Topology NNReal

namespace EndpointFN.Foundation

variable {n : ℕ} {a c D r δ : ℝ} {u : Point n → ℝ} {p : Point n → Point n}
  {x : Point n} {K : Set (Point n)}

private theorem subtract_paraboloid (a : ℝ) (y z v : Point n) :
    (a/2)*‖z-v‖^2 = (a/2)*‖y-v‖^2 + ⟪a • (y-v),z-y⟫ + (a/2)*‖z-y‖^2 := by
  have he : z-v = (y-v)+(z-y) := by abel
  rw [he, norm_add_sq_real, real_inner_smul_left]
  ring

theorem slope_at_upper_contact {y q : Point n} (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hy : K ∈ 𝓝 y)
    (hl : ∀ z ∈ K, u y + ⟪p y,z-y⟫ - c * ‖z-y‖^2 ≤ u z)
    (hu : ∀ z ∈ K, u z ≤ u y + ⟪q,z-y⟫ + (a/2)*‖z-y‖^2 + 0) :
    p y = q := by
  apply eq_of_lower_quadratic_upper_affine (W := fun z => u z - a/2*‖z-y‖^2)
    (show 0 ≤ c+a/2 by positivity) hy
  · intro z hz
    simp only [sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,mul_zero,sub_zero]
    linarith only [hl z hz]
  · intro z hz
    simp only [sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,mul_zero,sub_zero]
    linarith only [hu z hz]

theorem lipschitz_aperture_map (hc : 0 ≤ c) (ha : 0 ≤ a) (hr : 0 < r)
    (hu : ContinuousOn u (closedBall x (2*r)))
    (hl : ∀ y ∈ closedBall x (2*r), ∀ z ∈ closedBall x (2*r),
      u y + ⟪p y,z-y⟫ - c * ‖z-y‖^2 ≤ u z) (D : ℝ) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun y => p y - a • y)
      (upper_contacts u (closedBall x (2*r)) (closedBall x r) a D 0) := by
  have hsub : closedBall x r ⊆ ball x (2*r) := closedBall_subset_ball (by linarith)
  have hk := isCompact_upper_contacts hu (isCompact_closedBall x r)
    (hsub.trans ball_subset_closedBall) a D 0
  refine lipschitzOnWith_contact_slope (W := fun z => u z - a/2*‖z‖^2)
    (D := D+a*(‖x‖+r)) (show 0 ≤ c+a/2 by positivity) hk
    (upper_contacts_subset.trans hsub) ?_ ?_ ?_
  · intro y hy z hz
    have h := subtract_paraboloid a y z 0
    simp only [sub_zero] at h
    rw [inner_sub_left]
    linarith only [h,hl y hy z hz]
  · rintro y ⟨hy,q,_,hq⟩ z hz
    have h := subtract_paraboloid a y z 0
    simp only [sub_zero] at h
    have he := slope_at_upper_contact hc ha (closedBall_mem_nhds_of_mem (hsub hy))
      (hl y (ball_subset_closedBall (hsub hy))) hq
    rw [he,inner_sub_left]
    linarith only [h,hq z hz]
  · rintro y ⟨hy,q,hq,hs⟩
    have he := slope_at_upper_contact hc ha (closedBall_mem_nhds_of_mem (hsub hy))
      (hl y (ball_subset_closedBall (hsub hy))) hs
    refine (norm_sub_le _ _).trans (add_le_add (he ▸ hq) ?_)
    rw [norm_smul,Real.norm_of_nonneg ha]
    apply mul_le_mul_of_nonneg_left _ ha
    have ht := dist_triangle y x 0
    rw [dist_zero_right,dist_zero_right] at ht
    linarith only [mem_closedBall.mp hy,ht]

theorem aperture_slope_cover (hc : 0 ≤ c) (ha : 0 < a) (hr : 0 < r)
    (hδ : 0 < δ) (hδ' : δ < 1) (hD : a*r ≤ D)
    (hu : ContinuousOn u (closedBall x (2*r)))
    (hl : ∀ y ∈ closedBall x (2*r), ∀ z ∈ closedBall x (2*r),
      u y + ⟪p y,z-y⟫ - c * ‖z-y‖^2 ≤ u z)
    (ho : ∀ y ∈ closedBall x (2*r), ∀ z ∈ closedBall x (2*r),
      u y - u z < a/2*(δ*r)^2) :
    ball (-(a • x)) (a*((1-δ)*r)) ⊆ Set.image (fun y => p y - a • y)
      (upper_contacts u (closedBall x (2*r)) (closedBall x r) a D 0) := by
  intro t ht
  let v := -(a⁻¹ • t)
  have hev : a • v = -t := by unfold v; rw [smul_neg,smul_inv_smul₀ ha.ne']
  have hv : dist v x < (1-δ)*r := by
    apply lt_of_mul_lt_mul_left _ ha.le
    rw [dist_eq_norm, ← Real.norm_of_nonneg ha.le, ← norm_smul,smul_sub,hev,
      ← dist_eq_norm,← dist_neg_neg,neg_neg,Real.norm_of_nonneg ha.le]
    exact ht
  have hkv : v ∈ closedBall x (2*r) := mem_closedBall.mpr (by nlinarith only [hv,hδ,hr])
  obtain ⟨y,hy,hmax⟩ := (isCompact_closedBall x (2*r)).exists_isMaxOn ⟨v,hkv⟩
    (hu.sub (show Continuous (fun z : Point n => a/2*‖z-v‖^2) by fun_prop).continuousOn)
  have hnear : ‖y-v‖ < δ*r := by
    have hs : u v - a/2*‖v-v‖^2 ≤ u y - a/2*‖y-v‖^2 := hmax hkv
    rw [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at hs
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    apply lt_of_mul_lt_mul_left _ (half_pos ha).le
    linarith only [hs,ho y hy v hkv]
  have hyr : y ∈ closedBall x r := by
    rw [← dist_eq_norm] at hnear
    exact mem_closedBall.mpr (by linarith only [hnear,hv,dist_triangle y v x])
  have hsup (z) (hz : z ∈ closedBall x (2*r)) :
      u z ≤ u y + ⟪a • (y-v),z-y⟫ + (a/2)*‖z-y‖^2 + 0 := by
    have hs : u z - a/2*‖z-v‖^2 ≤ u y - a/2*‖y-v‖^2 := hmax hz
    linarith only [hs,subtract_paraboloid a y z v]
  have he := slope_at_upper_contact hc ha.le (closedBall_mem_nhds_of_mem
      (closedBall_subset_ball (by linarith : r < 2*r) hyr)) (hl y hy) hsup
  refine ⟨y,⟨hyr,_,?_,hsup⟩,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg ha.le]
    exact (mul_le_mul_of_nonneg_left (by nlinarith : ‖y-v‖ ≤ r) ha.le).trans hD
  · change p y - a • y = t
    rw [he,smul_sub,hev]
    abel

end EndpointFN.Foundation
end
