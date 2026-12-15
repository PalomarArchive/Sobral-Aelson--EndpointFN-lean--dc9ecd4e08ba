module

public import EndpointFN.Frozen.ClassicalSource
public import EndpointFN.Profile.LogBounds
import EndpointFN.Foundation.Hessian
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Classical sources for the two logarithmic perturbations

Both sources are obtained on the full punctured ball. Local equality there
determines their Hessians regardless of the assigned values at the origin.
The general radial estimate then gives a common constant and radius.
-/

public section

open Set Metric Filter
open scoped Topology ContDiff

namespace EndpointFN.Profile

variable {n : ℕ} {α : ℝ} {F : Sym n → ℝ} {h v w : Point n → ℝ}

private theorem radial_source (hF : Continuous F)
    (hh : ContDiffOn ℝ ∞ h (ball 0 1 \ {0})) {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Ioo (0 : ℝ) 1))
    (hv : ∀ x ∈ ball (0 : Point n) 1 \ {0}, v x = h x * φ ‖x‖) :
    ∃ g : Point n → ℝ, classical_source F (ball 0 1 \ {0}) v g ∧
      ContinuousOn g (ball 0 1 \ {0}) ∧
      ∀ x ∈ ball (0 : Point n) 1 \ {0}, ∀ H : Sym n,
        has_hessian (fun y => h y * φ ‖y‖) x H → g x = F H := by
  let V := ball (0 : Point n) 1 \ {0}
  have hV : IsOpen V := isOpen_ball.sdiff isClosed_singleton
  have hn : ContDiffOn ℝ 2 (fun y : Point n => ‖y‖) V :=
    contDiffOn_id.norm ℝ fun _ hy => hy.2
  have hm : MapsTo (fun y : Point n => ‖y‖) V (Ioo (0 : ℝ) 1) :=
    fun _ hy => ⟨norm_pos_iff.mpr hy.2, mem_ball_zero_iff.mp hy.1⟩
  have hc : ContDiffOn ℝ 2 v V :=
    ((hh.of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)).mul (hφ.comp hn hm)).congr hv
  obtain ⟨A,hA,hH⟩ := Foundation.exists_continuous_hessian hV hc
  refine ⟨F ∘ A, ⟨hV,fun x hx => ⟨A x,hH x hx,rfl⟩⟩, hF.comp_continuousOn hA, ?_⟩
  intro x hx H he
  have heq : v =ᶠ[𝓝 x] (fun y => h y * φ ‖y‖) :=
    (show EqOn v (fun y => h y * φ ‖y‖) V from fun {y} hy => hv y hy).eventuallyEq_of_mem (hV.mem_nhds hx)
  apply congrArg F
  apply Subtype.ext
  refine Matrix.ext fun i j => ?_
  rw [(hH x hx).2.2 i j, he.2.2 i j, (heq.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]

/-- Use the same two continuous classical sources in every estimate of Proposition 7.1. -/
theorem log_sources (hF : Continuous F) (hh : ContDiffOn ℝ ∞ h (ball 0 1 \ {0}))
    (hS1 : ∀ φ : ℝ → ℝ, ContDiffOn ℝ 2 φ (Ioo (0 : ℝ) 1) →
      (∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ φ r) →
      ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ x ∈ ball (0 : Point n) 1 \ {0}, ‖x‖ < δ →
        ∃ H : Sym n, has_hessian (fun y => h y * φ ‖y‖) x H ∧
          |F H| ≤ C * (‖x‖ ^ α * |deriv φ ‖x‖| +
            ‖x‖ ^ (1 + α) * |deriv (deriv φ) ‖x‖|))
    (m : ℝ) {v w : Point n → ℝ}
    (hv : ∀ x ∈ ball (0 : Point n) 1 \ {0}, v x = h x * (1 + Real.log (1 / ‖x‖)) ^ m)
    (hw : ∀ x ∈ ball (0 : Point n) 1 \ {0}, w x = h x * Real.log (1 + Real.log (1 / ‖x‖)) ^ m) :
    ∃ g k : Point n → ℝ,
      classical_source F (ball 0 1 \ {0}) v g ∧ classical_source F (ball 0 1 \ {0}) w k ∧
      ContinuousOn g (ball 0 1 \ {0}) ∧ ContinuousOn k (ball 0 1 \ {0}) ∧
      ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
        ∀ x ∈ ball (0 : Point n) 1 \ {0}, ‖x‖ < δ →
          let b := 1 + Real.log (1 / ‖x‖)
          |g x| ≤ C * ‖x‖ ^ (α - 1) * b ^ (m - 1) ∧
          |k x| ≤ C * ‖x‖ ^ (α - 1) * Real.log b ^ (m - 1) / b := by
  obtain ⟨g,hg,hgc,heg⟩ := radial_source hF hh (contDiffOn_log_power m) hv
  obtain ⟨k,hk,hkc,hek⟩ := radial_source hF hh (contDiffOn_iterated_log_power m) hw
  obtain ⟨A,δ₁,hA,hδ₁,h₁⟩ := hS1 _ (contDiffOn_log_power m)
    (fun _ hr => Real.rpow_nonneg (zero_le_one.trans (one_lt_radial_log hr.1 hr.2).le) m)
  obtain ⟨B,δ₂,hB,hδ₂,h₂⟩ := hS1 _ (contDiffOn_iterated_log_power m)
    (fun _ hr => Real.rpow_nonneg (Real.log_pos (one_lt_radial_log hr.1 hr.2)).le m)
  obtain ⟨D,δ,hD,hδ,hd⟩ := log_derivative_bounds α m
  refine ⟨g,k,hg,hk,hgc,hkc,max A B * D,min δ (min δ₁ δ₂),
    mul_pos (hA.trans_le (le_max_left A B)) hD,lt_min hδ (lt_min hδ₁ hδ₂),?_⟩
  intro x hx hxδ b
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx.2
  have hr1 := mem_ball_zero_iff.mp hx.1
  have hb : 1 < b := one_lt_radial_log hr hr1
  have hb0 := zero_lt_one.trans hb
  obtain ⟨hrδ,hrδ₁,hrδ₂⟩ := (show ‖x‖ < δ ∧ ‖x‖ < δ₁ ∧ ‖x‖ < δ₂ by
    simpa only [lt_min_iff] using hxδ)
  obtain ⟨hd₁,hd₂⟩ := hd _ hr hr1 hrδ
  obtain ⟨H,hH,he⟩ := h₁ x hx hrδ₁
  obtain ⟨K,hK,hf⟩ := h₂ x hx hrδ₂
  rw [heg x hx H hH, hek x hx K hK]
  have hs : 0 ≤ ‖x‖ ^ (α - 1) := Real.rpow_nonneg hr.le _
  constructor
  · refine (he.trans (mul_le_mul_of_nonneg_left hd₁ hA.le)).trans ?_
    change A * (D * ‖x‖ ^ (α - 1) * b ^ (m - 1)) ≤ _
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left A B) hD.le) hs) (Real.rpow_nonneg hb0.le _)
  · refine (hf.trans (mul_le_mul_of_nonneg_left hd₂ hB.le)).trans ?_
    change B * (D * ‖x‖ ^ (α - 1) * Real.log b ^ (m - 1) / b) ≤ _
    rw [← mul_div_assoc, ← mul_assoc, ← mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right A B) hD.le) hs)
      (Real.rpow_nonneg (Real.log_pos hb).le _)) hb0.le

end EndpointFN.Profile
end
