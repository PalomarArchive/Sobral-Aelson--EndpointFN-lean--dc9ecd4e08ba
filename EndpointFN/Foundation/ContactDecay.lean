module

public import EndpointFN.Foundation.GlobalContacts
public import EndpointFN.Foundation.MaximalCover
import EndpointFN.Foundation.PucciLocalExpansion
import EndpointFN.Foundation.LocalPucciReplacement
import EndpointFN.Foundation.ApertureGain
import EndpointFN.Foundation.ContactTransfer

/-! # Local decay of the exceptional set for the convex extremal equation

The aperture multiplier A is fixed before the desired volume loss ε.
The smallness threshold for the source can then depend on ε.
-/

public section

open Set MeasureTheory Metric
open scoped RealInnerProductSpace

namespace EndpointFN.Foundation

variable {n : ℕ} {l L : ℝ}

theorem exists_contact_decay (hn : 2 ≤ n) (hl : 0 < l) (hlL : l < L) :
    ∃ q : ℝ, 1 < q ∧ q < n ∧ ∃ A : ℝ, 1 < A ∧ ∃ C : ℝ, 2 ≤ C ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (f v : Point n → ℝ), Continuous f → (∀ z, 0 ≤ f z) →
      ContinuousOn v (closedBall 0 4096) →
      ordinary_subsolution_rhs (pucci L l) (ball 0 4096) v (-f) →
      ordinary_supersolution_rhs (pucci L l) (ball 0 4096) v (-f) →
      ∀ M : ℝ, 0 < M → ∀ y ∈ good_contacts v M,
      ∃ p : Point n, ‖p‖ ≤ 2*M ∧
        (∀ w ∈ closedBall 0 4096, -(M/2)*‖w-y‖^2 ≤ v w - v y - ⟪p,w-y⟫) ∧
        ∀ r : ℝ, 0 < r → r ≤ 4 →
        (∃ z ∈ ball y r, z ∉ high_average (fun x => f x ^ q) ((δ*M)^q)) →
        (∀ w ∈ closedBall y r, v w - v y - ⟪p,w-y⟫ ≤ C*M*r^2) ∧
        volume.real ((ball 0 1 \ good_contacts v (A*M)) ∩ closedBall y r) ≤
          ε * volume.real (ball y r) := by
  obtain ⟨q,hq,hqn,H,hH,hrep⟩ := exists_local_pucci_replacement hn hl hlL.le
  obtain ⟨B,hB,hexp⟩ := exists_pucci_local_expansion hn hl hlL
  have hH' := zero_lt_one.trans_le hH
  have hB' := zero_lt_one.trans_le hB
  let C := 2*B*H + 2*H + 2
  have hC : 2 ≤ C := by unfold C; linarith only [hH,mul_pos hB' hH']
  let A := 10*(C+1)
  have hA : 1 < A := by unfold A; linarith
  refine ⟨q,hq,hqn,A,hA,C,hC,?_⟩
  intro ε hε
  obtain ⟨η,hη,hgain⟩ := exists_aperture_gain (by omega : 0 < n) hl hlL.le hε
  let δ := min 1 (η/H)
  have hδ : 0 < δ := lt_min one_pos (div_pos hη hH')
  have hη' : H*δ ≤ η := by
    rw [mul_comm]
    exact (le_div_iff₀ hH').mp (min_le_right _ _)
  have hδ' : H*δ ≤ H := mul_le_of_le_one_right hH'.le (min_le_left _ _)
  refine ⟨δ,hδ,?_⟩
  intro f v hc hf hv hvs hvp M hM y hy
  obtain ⟨p,hp,hlow⟩ := exists_support_of_good_contact hy
  refine ⟨p,hp,hlow,?_⟩
  rintro r hr hr₄ ⟨z,hz,hgood⟩
  let u := fun w => v w - v y - ⟪p,w-y⟫
  obtain ⟨hsub,huc,hus,hup⟩ := centered_rhs hv hvs hvp hy.1 hr₄ p
  obtain ⟨h,hsol,hh,hd,he⟩ := hrep y z r (δ*M) M f u hr (mul_pos hδ hM)
    hM hc hf hz hgood huc hus hup (by simp [u]) (fun w hw => hlow w (hsub hw))
  have hs : closedBall y r ⊆ closedBall y (64*r) :=
    closedBall_subset_closedBall (by linarith)
  have hub (w) (hw : w ∈ closedBall y r) : u w ≤ C*M*r^2 := by
    have hC' : H + H*δ ≤ C := by
      unfold C
      linarith only [hδ',mul_pos hB' hH']
    have hmul := mul_le_mul_of_nonneg_right hC' (mul_nonneg hM.le (sq_nonneg r))
    linarith only [hmul,(hd w (hs hw)).2, (abs_le.mp (hh w (hs hw))).2]
  refine ⟨hub,?_⟩
  have hs' : closedBall y (2*r) ⊆ closedBall y (64*r) :=
    closedBall_subset_closedBall (by linarith)
  have hsize := hgain y r M (h-u) hr hM he (by
    intro w hw a ha
    simp only [Pi.sub_apply]
    have hmul := mul_le_mul_of_nonneg_right hη' (mul_nonneg hM.le (sq_nonneg r))
    linarith only [(hd w (hs' hw)).1,(hd a (hs' ha)).2,hmul])
  have hc' : ContinuousOn (h-u) (closedBall y (2*r)) :=
    he.2.1.mono (closedBall_subset_ball (by linarith))
  have haff := hexp y r (H*M) h hr (mul_pos hH' hM) hsol hh
  rw [← mul_assoc B H M] at haff
  exact exceptional_bound_of_error_contacts (by omega) hM hr hr₄
    (by linarith : 1 ≤ C) (show 2*(B*H)+1 ≤ C by unfold C; linarith)
    (le_refl A) hp hlow hub haff hc' hsize

end EndpointFN.Foundation
end
