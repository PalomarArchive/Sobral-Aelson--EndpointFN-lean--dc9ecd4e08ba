module

public import EndpointFN.Foundation.ApertureSet
public import EndpointFN.Foundation.PerronRhsBasic
import EndpointFN.Foundation.RhsComparison
import EndpointFN.Foundation.BoundaryBarriers
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Global supporting paraboloids and the centered equation -/

@[expose] public section

open Set Metric
open scoped RealInnerProductSpace

namespace EndpointFN.Foundation

/-- The outer ball contains all comparison balls, including those used
when the nearest contact is two units away. -/
def good_contacts {n : ℕ} (v : Point n → ℝ) (M : ℝ) : Set (Point n) :=
  upper_contacts (-v) (closedBall 0 4096) (closedBall 0 1) M (2*M) 0

variable {n : ℕ} {v f : Point n → ℝ} {M N r : ℝ} {y : Point n}
  {G : Sym n → ℝ}

theorem good_contacts_mono (h : M ≤ N) : good_contacts v M ⊆ good_contacts v N :=
  upper_contacts_mono h (by linarith) le_rfl

theorem isCompact_good_contacts (hv : ContinuousOn v (closedBall 0 4096)) (M : ℝ) :
    IsCompact (good_contacts v M) :=
  isCompact_upper_contacts hv.neg (isCompact_closedBall _ _)
    (closedBall_subset_closedBall (by norm_num)) _ _ _

theorem good_contacts_nonempty (hv : ContinuousOn v (closedBall 0 4096)) (hM : 0 < M)
    (hvb : ∀ z ∈ closedBall 0 4096, 0 ≤ v z ∧ v z ≤ M/2) :
    (good_contacts v M).Nonempty := by
  have hz : (0 : Point n) ∈ closedBall 0 4096 := mem_closedBall_self (by norm_num)
  obtain ⟨x,hx,hx'⟩ := (isCompact_closedBall _ _).exists_isMinOn ⟨0,hz⟩
    (hv.add (show Continuous (fun z => M/2 * ‖z‖^2) by fun_prop).continuousOn)
  have h0 : v x + M/2*‖x‖^2 ≤ v 0 + M/2*‖(0 : Point n)‖^2 := hx' hz
  rw [norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at h0
  have hb : ‖x‖ ≤ 1 := by
    have haux : ‖x‖^2 ≤ 1 := by
      apply le_of_mul_le_mul_left _ (half_pos hM)
      linarith only [h0,(hvb x hx).1,(hvb 0 hz).2]
    nlinarith
  refine ⟨x,mem_closedBall_zero_iff.mpr hb,M • x,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg hM.le]
    nlinarith
  intro z hz'
  have hs : v x + M/2*‖x‖^2 ≤ v z + M/2*‖z‖^2 := hx' hz'
  have he := norm_add_sq_real x (z-x)
  rw [add_sub_cancel] at he
  rw [he] at hs
  rw [Pi.neg_apply,Pi.neg_apply,real_inner_smul_left]
  linarith only [hs]

theorem exists_support_of_good_contact (hy : y ∈ good_contacts v M) :
    ∃ p : Point n, ‖p‖ ≤ 2*M ∧ ∀ z ∈ closedBall 0 4096,
      -(M/2)*‖z-y‖^2 ≤ v z - v y - ⟪p,z-y⟫ := by
  obtain ⟨_,p,hp,hs⟩ := hy
  refine ⟨-p,by rwa [norm_neg],?_⟩
  intro z hz
  have h := hs z hz
  simp only [Pi.neg_apply,inner_neg_left] at h ⊢
  linarith

theorem centered_rhs (hv : ContinuousOn v (closedBall 0 4096))
    (hsub : ordinary_subsolution_rhs G (ball 0 4096) v f)
    (hsup : ordinary_supersolution_rhs G (ball 0 4096) v f)
    (hy : y ∈ closedBall 0 1) (hr : r ≤ 4) (p : Point n) :
    let u := fun x => v x - v y - ⟪p,x-y⟫
    closedBall y (512*r) ⊆ closedBall (0 : Point n) 4096 ∧
    ContinuousOn u (closedBall y (512*r)) ∧
    ordinary_subsolution_rhs G (ball y (512*r)) u f ∧
    ordinary_supersolution_rhs G (ball y (512*r)) u f := by
  intro u
  let a := fun x => v y - ⟪p,y⟫ + ⟪p,x⟫
  have ha : ContDiff ℝ 2 a :=
    contDiff_const.add ((innerSL ℝ p).contDiff)
  have haj (x) : has_hessian a x 0 :=
    has_hessian_affine (innerSL ℝ p) _ x
  have hK : closedBall y (512*r) ⊆ ball (0 : Point n) 4096 := by
    intro z hz
    rw [mem_ball]
    linarith only [dist_triangle z y 0,mem_closedBall.mp hz,mem_closedBall.mp hy,hr]
  have he : u = v-a := by
    funext x
    unfold u a
    rw [Pi.sub_apply,inner_sub_right]
    ring
  rw [he]
  have hcont := (hv.mono (hK.trans ball_subset_closedBall)).sub ha.continuous.continuousOn
  refine ⟨hK.trans ball_subset_closedBall,hcont,⟨isOpen_ball,hcont.mono ball_subset_closedBall,?_⟩,
    isOpen_ball,hcont.mono ball_subset_closedBall,?_⟩
  · intro z hz w hw H hH hm
    have hs := hsub.2.2 z (hK (ball_subset_closedBall hz)) (a+w) (ha.contDiffAt.add hw)
      _ (has_hessian_add (haj z) hH)
    rw [zero_add,← sub_sub] at hs
    exact hs ((hm.isLocalMax (isOpen_ball.mem_nhds hz)).isLocalMaxOn _)
  · intro z hz w hw H hH hm
    have hs := hsup.2.2 z (hK (ball_subset_closedBall hz)) (a+w) (ha.contDiffAt.add hw)
      _ (has_hessian_add (haj z) hH)
    rw [zero_add,← sub_sub] at hs
    exact hs ((hm.isLocalMin (isOpen_ball.mem_nhds hz)).isLocalMinOn _)

end EndpointFN.Foundation
end
