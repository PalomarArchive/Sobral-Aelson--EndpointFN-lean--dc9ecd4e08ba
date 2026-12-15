module

public import EndpointFN.Foundation.ApertureArea
import EndpointFN.Foundation.ApertureGeometry
import EndpointFN.Foundation.SemiconvexJet
import EndpointFN.Foundation.MaximalCover

/-! # Comparing the contact volumes at consecutive openings -/

public section

open Set Metric MeasureTheory PLaplacian
open scoped RealInnerProductSpace

namespace EndpointFN.Foundation

variable {n : ℕ} {l L a c r δ D : ℝ} {q : Point n → ℝ} {x : Point n}

/-- The slope image covers almost the full ball. The coefficient on contacts
already present at δa tends to one as δ tends to zero. -/
theorem aperture_step (hn : 0 < n) (hl : 0 < l) (hlL : l ≤ L)
    (hr : 0 < r) (ha : 0 < a) (hδ : 0 < δ) (hδ' : δ < 1) (hD : a*r ≤ D)
    (hq : ConvexOn ℝ univ q) (hc : 0 ≤ c)
    (hu : ordinary_subsolution (pucci L l) (ball x (2*r)) (fun y => q y - c*‖y‖^2))
    (ho : ∀ y ∈ closedBall x (2*r), ∀ z ∈ closedBall x (2*r),
      (q y - c*‖y‖^2) - (q z - c*‖z‖^2) < a/2*(δ*r)^2) :
    let u := fun y => q y - c*‖y‖^2
    let V := fun b => volume.real
      (upper_contacts u (closedBall x (2*r)) (closedBall x r) b D 0)
    (1-δ)^n * volume.real (ball x r) ≤
      (1+L/l*δ)^n * V (δ*a) + (1+L/l)^n * (V a - V (δ*a)) := by
  intro u V
  let P := fun y => subgradSel q y - (2*c) • y
  have hcu : ContinuousOn u (closedBall x (2*r)) :=
    ((convex_continuous hq).sub (continuous_const.mul (continuous_norm.pow 2))).continuousOn
  have hlower (y) (_ : y ∈ closedBall x (2*r)) (z) (_ : z ∈ closedBall x (2*r)) :
      u y + ⟪P y,z-y⟫ - c*‖z-y‖^2 ≤ u z := semiconvex_lower_support hq c y z
  obtain ⟨_,hLip⟩ := lipschitz_aperture_map hc ha.le hr hcu hlower D
  have hcov := aperture_slope_cover hc ha hr hδ hδ' hD hcu hlower ho
  have hK := isCompact_upper_contacts hcu (isCompact_closedBall x r)
    (closedBall_subset_closedBall (by linarith : r ≤ 2*r))
  have hba := mul_le_of_le_one_left ha.le hδ'.le
  have hL := hl.trans_le hlL
  have hres := volume_slope_image_split (hK (δ*a) D 0) (hK a D 0)
    (upper_contacts_mono hba le_rfl le_rfl)
    (by positivity : 0 ≤ (a+L/l*(δ*a))^n) (by positivity : 0 ≤ (a+L/l*a)^n)
    hLip hcov (aperture_det_ae hn hl hlL hr hq hc hu (by positivity) hba D)
    (aperture_det_ae hn hl hlL hr hq hc hu ha.le le_rfl D)
  have hp : 0 < 1-δ := by linarith
  rw [real_volume_ball _ (show 0 < a*((1-δ)*r) by positivity),
    show a+L/l*(δ*a) = a*(1+L/l*δ) by ring,show a+L/l*a = a*(1+L/l) by ring,
    mul_pow,mul_pow,mul_pow,mul_pow] at hres
  rw [real_volume_ball x hr]
  apply le_of_mul_le_mul_left _ (pow_pos ha n)
  simp only [mul_add, mul_sub,mul_assoc] at hres ⊢
  exact hres

end EndpointFN.Foundation
end
