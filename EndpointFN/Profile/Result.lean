module

public import EndpointFN.Frozen.Elliptic
public import EndpointFN.Frozen.ClassicalSource
public import EndpointFN.Frozen.LocalLp
public import EndpointFN.Frozen.LocalWeakLp
import EndpointFN.Profile.LogSources
import EndpointFN.Profile.LogExtension
import EndpointFN.Profile.LogEstimates
import EndpointFN.Profile.SourceCone
import EndpointFN.Profile.ProfileTails
import EndpointFN.Profile.RadialProduct

/-! # Proposition 7.1, including the lower estimate for the same source -/

public section
open Set Metric MeasureTheory
open scoped ENNReal ContDiff
namespace EndpointFN.Profile

theorem singular_profile_test :
    ∀ (n : ℕ) (l L α : ℝ), 2 ≤ n → 0 < l → l ≤ L → 0 < α → α < 1 →
    ∀ F : Sym n → ℝ, elliptic l L F →
    (∀ (t : ℝ) (X : Sym n), 0 < t → F (t • X) = t * F X) →
    let U := ball (0 : Point n) 1
    let V := U \ {0}
    ∀ h : Point n → ℝ, (∃ x ∈ V, h x ≠ 0) → ContDiffOn ℝ ∞ h V →
    classical_source F V h (fun _ => 0) →
    (∀ (t : ℝ) (x : Point n), 0 < t → x ∈ V → t • x ∈ V →
      h (t • x) = t ^ (1 + α) * h x) →
    (∀ φ : ℝ → ℝ, ContDiffOn ℝ 2 φ (Ioo (0 : ℝ) 1) →
      (∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ φ r) →
      ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ x ∈ V, ‖x‖ < δ →
        ∃ H : Sym n, has_hessian (fun y => h y * φ ‖y‖) x H ∧
          |F H| ≤ C * (‖x‖ ^ α * |deriv φ ‖x‖| +
            ‖x‖ ^ (1 + α) * |deriv (deriv φ) ‖x‖|)) ∧
    (let p := (n : ℝ) / (1 - α)
     1 - (n : ℝ) / p = α ∧
     ∀ m : ℝ,
       ∀ v w : Point n → ℝ,
         (∀ x ∈ V, v x = h x * (1 + Real.log (1 / ‖x‖)) ^ m) →
         (∀ x ∈ V, w x = h x * Real.log (1 + Real.log (1 / ‖x‖)) ^ m) →
         ∃ g k : Point n → ℝ,
           classical_source F V v g ∧ classical_source F V w k ∧
           (∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
             ∀ x ∈ V, ‖x‖ < δ →
               let b := 1 + Real.log (1 / ‖x‖)
               |g x| ≤ C * ‖x‖ ^ (α - 1) * b ^ (m - 1) ∧
               |k x| ≤ C * ‖x‖ ^ (α - 1) * Real.log b ^ (m - 1) / b) ∧
           (m = 1 → local_weak_lp p U g ∧ ¬ local_lp p U g) ∧
           (1 < m → ¬ local_weak_lp p U g) ∧ local_lp p U k ∧
           (0 < m →
             let w₀ := ({0}ᶜ : Set (Point n)).indicator w
             w₀ 0 = 0 ∧ HasGradientAt w₀ 0 0 ∧
             ∀ M ε : ℝ, 0 < ε → ∃ x ∈ V, ‖x‖ < ε ∧
               M < |w₀ x| / ‖x‖ ^ (1 + α))) :=
  by
    intro n l L α hn hl hlL ha ha1 F hF hpos U V h hne hh heq hhom
    have hS := radial_product_estimate hn hl hlL hF hpos hh heq hhom
    refine ⟨hS,?_⟩
    intro p
    refine ⟨(profile_critical_exponent hn ha ha1).2.1,?_⟩
    intro m v w hv hw
    obtain ⟨g,k,hg,hk,hgc,hkc,hupper⟩ := log_sources hF.1 hh hS m hv hw
    have hcone := source_cone hn hl ha hF hpos hne hh heq hhom hv hg
    obtain ⟨hweak,hfail,hstrong⟩ := profile_tails hn ha ha1 hgc hkc hupper hcone
    obtain ⟨C,hC,hgrowth⟩ := profile_scaling hh hhom
    exact ⟨g,k,hg,hk,hupper,hweak,hfail,hstrong,
      log_extension ha hne hhom hC (fun x hx => (hgrowth x hx).1) m hw⟩

end EndpointFN.Profile
end
