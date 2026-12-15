module

public import EndpointFN.Foundation.RhsComparison
import EndpointFN.Foundation.Pucci
import EndpointFN.Foundation.PucciFamily
import EndpointFN.Foundation.PerronTest
import EndpointFN.Foundation.BoundaryBarriers
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Comparison and superposition for continuous sources -/

public section

open Set

namespace EndpointFN.Foundation

variable {n : ℕ} {l L : ℝ} {F : Sym n → ℝ} {U : Set (Point n)}
  {u v f g : Point n → ℝ}

theorem ordinary_supersolution_rhs_dual
    (hu : ordinary_subsolution_rhs (fun X => -F (-X)) U (-u) (-f)) :
    ordinary_supersolution_rhs F U u f := by
  refine ⟨hu.1, by simpa only [neg_neg] using hu.2.1.neg, ?_⟩
  intro x hx w hw H hH hm
  have ht := hu.2.2 x hx (-w) hw.neg _ (has_hessian_neg hH)
  simp only [neg_neg, Pi.neg_apply, neg_le_neg_iff] at ht
  apply ht
  convert hm.neg using 1
  funext y
  simp only [Pi.sub_apply, Pi.neg_apply]
  ring

theorem ordinary_supersolution_max_add_rhs (hn : 0 < n) (hl : 0 < l) (hlL : l ≤ L)
    (hu : ordinary_supersolution_rhs (pucci L l) U u f)
    (hv : ordinary_supersolution_rhs (pucci L l) U v g)
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) :
    ordinary_supersolution_rhs (pucci L l) U (u+v) (f+g) := by
  apply ordinary_supersolution_rhs_dual
  have hu' := ordinary_subsolution_rhs_dual hu
  have hv' := ordinary_subsolution_rhs_dual hv
  simp only [pucci_neg, neg_neg, neg_add] at hu' hv' ⊢
  exact ordinary_subsolution_min_add_rhs hn hl hlL hu' hv' hf.neg hg.neg

/-- A nonnegative scalar multiplies solution and datum together. -/
theorem ordinary_supersolution_max_mul_rhs (hl : 0 < l) (hlL : l ≤ L)
    (hu : ordinary_supersolution_rhs (pucci L l) U u f) {a : ℝ} (ha : 0 ≤ a) :
    ordinary_supersolution_rhs (pucci L l) U (fun x => a * u x) (fun x => a * f x) := by
  rcases ha.eq_or_lt with he|ha
  · subst a
    simp only [zero_mul]
    apply ordinary_supersolution_rhs_dual
    simp only [pucci_neg, neg_neg, Pi.neg_def, neg_zero]
    refine ordinary_subsolution_rhs_of_has_hessian (in_family_pucci_min hl hlL).1 hl.le
      hu.1 fun x _ => ⟨0, ?_, (pucci_zero _ _).ge⟩
    simpa using has_hessian_affine (0 : Point n →L[ℝ] ℝ) 0 x
  refine ⟨hu.1,continuousOn_const.mul hu.2.1,?_⟩
  intro x hx w hw H hH hm
  have htest := hu.2.2 x hx _ (contDiffAt_const.mul hw) _
    (has_hessian_const_mul hH a⁻¹)
  rw [pucci_smul _ _ _ (inv_pos.mpr ha).le, inv_mul_le_iff₀ ha] at htest
  apply htest
  have he : u - (fun y => a⁻¹ * w y) =
      fun y => a⁻¹ * (((fun z => a * u z) - w) y) := by
    funext y
    simp only [Pi.sub_apply, mul_sub, inv_mul_cancel_left₀ ha.ne']
  rw [he]
  exact Filter.Eventually.mono hm fun _ hy => mul_le_mul_of_nonneg_left hy (inv_pos.mpr ha).le

/-- Ordered right-hand sides and boundary comparison on any bounded open set. -/
theorem ordinary_rhs_comparison (hn : 0 < n) (hl : 0 < l) (hlL : l ≤ L)
    (hF : elliptic l L F) (hk : IsCompact (closure U))
    (hu : ordinary_subsolution_rhs F U u f)
    (hv : ordinary_supersolution_rhs F U v g)
    (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (huc : ContinuousOn u (closure U)) (hvc : ContinuousOn v (closure U))
    (hgf : ∀ x ∈ U, g x ≤ f x) (hb : ∀ x ∈ frontier U, u x ≤ v x) :
    ∀ x ∈ closure U, u x ≤ v x := by
  have ht := pucci_difference_rhs hn hl hlL hF hu hv hf hg
  have hs : ordinary_subsolution (pucci L l) U (u-v) := by
    refine ⟨ht.1,ht.2.1,?_⟩
    intro x hx w hw H hH hm
    exact (sub_nonneg.mpr (hgf x hx)).trans (ht.2.2 x hx w hw H hH hm)
  have hp := in_family_pucci_max (n := n) hl hlL
  have hz : ∀ z : Point n, has_hessian (fun _ => (0 : ℝ)) z 0 := by
    intro z
    simpa using has_hessian_affine (0 : Point n →L[ℝ] ℝ) 0 z
  have ht' := ordinary_subsolution_le_smooth (v := fun _ => 0) hn hl hp.1 hk hs
    (huc.sub hvc) continuousOn_const contDiffOn_const (fun z _ => ⟨0,hz z,hp.2.le⟩)
    (fun z hm => sub_nonpos.mpr (hb z hm))
  exact fun x hx => sub_nonpos.mp (ht' x hx)

end EndpointFN.Foundation
end
