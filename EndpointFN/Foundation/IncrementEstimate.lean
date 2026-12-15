module

public import EndpointFN.Foundation.PerronBasic
public import EndpointFN.Frozen.InFamily
import EndpointFN.Foundation.OrdinaryDifference
import EndpointFN.Foundation.PerronTranslation
import EndpointFN.Foundation.SmoothABPDual
import EndpointFN.Foundation.Viscosity
import EndpointFN.Foundation.PucciFamily

/-! # Application of the two Pucci inequalities to translated increments -/

public section

open Set Metric

namespace EndpointFN.Foundation

variable {n : ℕ} {l L : ℝ} {F : Sym n → ℝ} {U V : Set (Point n)} {u : Point n → ℝ}

private theorem translate_subsolution_on (hu : ordinary_subsolution F U u)
    (hV : IsOpen V) {v : Point n} (h : ∀ y ∈ V, y+v ∈ U) :
    ordinary_subsolution F V (fun y => u (y+v)) := by
  have hs : V ⊆ (Homeomorph.addRight v) ⁻¹' U := fun _ hy => h _ hy
  simpa only [sub_zero] using
    restrict_ordinary_subsolution (ordinary_subsolution_translate hu v 0) hV hs

theorem pucci_increment (hn : 0 < n) (hl : 0 < l) (hlL : l ≤ L)
    (hF : elliptic l L F) (hu : homogeneous_solution F U u)
    (hV : IsOpen V) (hsub : V ⊆ U) {v : Point n} (htrans : ∀ y ∈ V, y+v ∈ U) :
    let f := fun y => u (y+v) - u y
    ordinary_subsolution (pucci L l) V f ∧ ordinary_subsolution (pucci L l) V (-f) := by
  have hup : ordinary_subsolution F U u :=
    ⟨hu.1, hu.2.1, fun x hx φ hd H hH => (hu.2.2 x hx φ hd H hH).1⟩
  have hun := ordinary_subsolution_neg_of_homogeneous hu
  have h₁ := pucci_subsolution_of_dual_sum hn hl hlL hF
    (translate_subsolution_on hup hV htrans) (restrict_ordinary_subsolution hun hV hsub)
  have h₂ := pucci_subsolution_of_dual_sum hn hl hlL hF
    (restrict_ordinary_subsolution hup hV hsub) (translate_subsolution_on hun hV htrans)
  change ordinary_subsolution _ _ (fun y => u (y+v) + -u y) at h₁
  change ordinary_subsolution _ _ (fun y => u y + -u (y+v)) at h₂
  intro f
  have he : -f = fun y => u y + -u (y+v) := by
    funext y
    change -(u (y+v) - u y) = _
    ring
  rw [he]
  exact ⟨by simpa only [f, sub_eq_add_neg] using h₁, h₂⟩

/-- The centered second difference uses just one translated increment and
a uniform estimate on a ball separated from the outer boundary. -/
theorem second_difference_step (hn : 0 < n) (hl : 0 < l) (hlL : l ≤ L)
    {γ K : ℝ}
    (hks : ∀ (a : Point n) (R : ℝ), 0 < R → ∀ f : Point n → ℝ,
      ContinuousOn f (ball a R) →
      ordinary_subsolution (pucci L l) (ball a R) (-f) →
      ordinary_subsolution (pucci L l) (ball a R) (- -f) →
      ∀ M : ℝ, 0 ≤ M → (∀ z ∈ ball a R, |f z| ≤ M) →
      ∀ y ∈ ball a (R / 2), ∀ z ∈ ball a (R / 2),
        |f y - f z| ≤ K * M * (dist y z / R) ^ γ)
    (hF : in_family l L F) (hu : homogeneous_solution F (ball 0 1) u)
    {x v : Point n} {R M : ℝ} (hR : 0 < R) (hx : ‖x‖ + 2*R ≤ 1)
    (hv : ‖v‖ < R/2) (hM : 0 ≤ M)
    (hb : ∀ z ∈ ball x R, |u (z+v) - u z| ≤ M) :
    ∀ z ∈ ball x (R/2),
      |(u (z+v)-u z) - (u (x+v)-u x)| ≤ K * M * (dist z x / R)^γ := by
  have hdist (y : Point n) (hy : y ∈ ball x R) : ‖y‖ < R + ‖x‖ := by
    rw [mem_ball, dist_eq_norm] at hy
    exact lt_of_le_of_lt (norm_le_norm_sub_add y x) (by linarith)
  have hsub : ball x R ⊆ ball (0 : Point n) 1 := by
    intro y hy
    rw [mem_ball, dist_zero_right]
    linarith only [hdist y hy, hR, hx]
  have htrans (y : Point n) (hy : y ∈ ball x R) : y+v ∈ ball (0 : Point n) 1 := by
    rw [mem_ball, dist_zero_right]
    exact lt_of_le_of_lt (norm_add_le y v) (by linarith only [hdist y hy, hR, hx, hv])
  obtain ⟨hp, hm⟩ := pucci_increment hn hl hlL hF.1 hu isOpen_ball hsub htrans
  have hpp := hp
  rw [← neg_neg (fun y => u (y+v) - u y)] at hpp
  intro z hz
  exact hks x R hR _ hp.2.1 hm hpp M hM hb z hz x (mem_ball_self (half_pos hR))

end EndpointFN.Foundation
end
