module

public import EndpointFN.Foundation.ApertureSet
public import EndpointFN.Foundation.PerronBasic
import EndpointFN.Foundation.ApertureStep
import EndpointFN.Foundation.ApertureScales
import EndpointFN.Foundation.ApertureLimit
import EndpointFN.Foundation.ConvexBasics
import EndpointFN.Foundation.SupConvolution
import EndpointFN.Foundation.MaximalCover

/-! # Almost full contact for subsolutions of small oscillation -/

public section

open Set MeasureTheory Metric

namespace EndpointFN.Foundation

variable {n : ℕ} {l L ε : ℝ}

theorem exists_aperture_gain (hn : 0 < n) (hl : 0 < l) (hlL : l ≤ L)
    (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (x : Point n) (r M : ℝ) (u : Point n → ℝ),
      0 < r → 0 < M → ordinary_subsolution (pucci L l) (ball x (64*r)) u →
      (∀ y ∈ closedBall x (2*r), ∀ z ∈ closedBall x (2*r), u y - u z ≤ η*M*r^2) →
      (1-ε) * volume.real (ball x r) ≤ volume.real
        (upper_contacts u (closedBall x (2*r)) (closedBall x r) M (M*r) 0) := by
  have hL := hl.trans_le hlL
  obtain ⟨δ,hδ,hδ',J,hcomp⟩ := exists_aperture_scales n
    (show 0 ≤ L/l by positivity) hε
  let η := δ^J * δ^2 / 8
  have hη : 0 < η := by unfold η; positivity
  refine ⟨η,hη,?_⟩
  intro x r M u hr hM hu hosc
  let K := closedBall x (2*r)
  let B := closedBall x r
  have hsub : K ⊆ ball x (64*r) := closedBall_subset_ball (by linarith)
  have hBK : B ⊆ K := closedBall_subset_closedBall (by linarith)
  apply volume_le_upper_contacts_of_approx (hu.2.1.mono hsub) (isCompact_closedBall x r) hBK
  intro e he
  obtain ⟨q,c,hc,hq,heq,hs⟩ := exists_semiconvex_subsolution hu
    (by positivity : 0 < 2*r) hsub (lt_min he (by positivity : 0 < η*M*r^2))
  let v := fun y => q y - c*‖y‖^2
  have hv : ContinuousOn v K :=
    ((PLaplacian.convex_continuous hq).sub
      (continuous_const.mul (continuous_norm.pow 2))).continuousOn
  refine ⟨v,fun y hy => ⟨(heq y hy).1,(heq y hy).2.trans
    (add_le_add_right (min_le_left _ _) _)⟩,?_⟩
  let a := fun k : ℕ => δ^k * M
  let S := fun k => upper_contacts v K B (a k) (M*r) 0
  have h₀ (k) : 0 < a k := mul_pos (pow_pos hδ _) hM
  have h₁ (k) : a k ≤ M := mul_le_of_le_one_left hM.le (pow_le_one₀ hδ.le hδ'.le)
  have h₂ : a 0 = M := by simp [a]
  have hstep (k) (hk : k < J) := by
    have hle : a J ≤ a k := mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hδ.le hδ'.le hk.le) hM.le
    have hbound (y) (hy : y ∈ K) (z) (hz : z ∈ K) :
        v y - v z < a k/2*(δ*r)^2 := by
      have h₃ : v y - v z ≤ 2*(η*M*r^2) := by
        change q y - c*‖y‖^2 - (q z - c*‖z‖^2) ≤ _
        linarith only [(heq y hy).2,(heq z hz).1,hosc y hy z hz,
          min_le_right e (η*M*r^2)]
      have h₄ : 2*(η*M*r^2) < a J/2*(δ*r)^2 := by
        unfold a η
        linarith only [show 0 < δ^J*δ^2*M*r^2 by positivity]
      exact h₃.trans_lt (h₄.trans_le (mul_le_mul_of_nonneg_right
        (by linarith : a J/2 ≤ a k/2) (sq_nonneg _)))
    have hres := aperture_step hn hl hlL hr (h₀ k) hδ hδ'
      (mul_le_mul_of_nonneg_right (h₁ k) hr.le) hq hc.le hs hbound
    exact hres
  have hfin : volume (S 0) ≠ ⊤ :=
    (isCompact_upper_contacts hv (isCompact_closedBall _ _) hBK _ _ _).measure_lt_top.ne
  have hadd : (1-ε) * volume.real (ball x r) ≤ volume.real (S 0) := by
    apply hcomp (fun k => volume.real (S k)) _ (positive_real_volume_ball x hr)
      (fun _ => measureReal_nonneg) (fun k => measureReal_mono
        (upper_contacts_mono ((h₁ k).trans_eq h₂.symm) le_rfl le_rfl) hfin)
    intro k hk
    have ha : a (k+1) = δ*a k := by unfold a; rw [pow_succ]; ring
    rw [show S (k+1) = upper_contacts v K B (δ*a k) (M*r) 0 by unfold S; rw [ha]]
    exact hstep k hk
  unfold S at hadd
  rwa [h₂] at hadd

end EndpointFN.Foundation
end
