module

public import EndpointFN.Foundation.PerronRhsBasic
import EndpointFN.Foundation.OrdinaryDifference
import EndpointFN.Foundation.PucciFamily
import EndpointFN.Foundation.Pucci
import EndpointFN.Foundation.Hessian
import EndpointFN.Foundation.ClassicalContact
import EndpointFN.Foundation.PerronTest
import EndpointFN.Foundation.Quadratic
import EndpointFN.Foundation.BoundaryBarriers
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Adding viscosity inequalities with continuous sources

One comparison at a constant level suffices. Strict separation at a test
persists in a neighborhood, even after a small quadratic perturbation.
The same argument gives Pucci comparison of differences and addition
for the concave extremal operator.
-/

public section

open Set Filter
open scoped Topology

namespace EndpointFN.Foundation

variable {n : ℕ} {l L : ℝ} {F G P : Sym n → ℝ} {U : Set (Point n)}
  {u v f g : Point n → ℝ}

theorem has_hessian_neg {x : Point n} {H : Sym n} (hH : has_hessian v x H) :
    has_hessian (-v) x (-H) := by
  change has_hessian (fun y => -v y) x (-H)
  simpa only [neg_one_mul, neg_one_smul] using has_hessian_const_mul hH (-1)

theorem has_hessian_add {x : Point n} {H K : Sym n}
    (hH : has_hessian u x H) (hK : has_hessian v x K) : has_hessian (u+v) x (H+K) := by
  simpa only [sub_neg_eq_add] using has_hessian_sub hH (has_hessian_neg hK)

theorem ordinary_subsolution_rhs_dual (hu : ordinary_supersolution_rhs F U u f) :
    ordinary_subsolution_rhs (fun X => -F (-X)) U (-u) (-f) := by
  refine ⟨hu.1, hu.2.1.neg, ?_⟩
  intro x hx w hw H hH hm
  refine neg_le_neg (hu.2.2 x hx _ hw.neg _ (has_hessian_neg hH) ?_)
  convert hm.neg using 1
  funext y
  simp only [Pi.sub_apply, Pi.neg_apply]
  ring

private theorem sum_test (hn : 0 < n) (hl : 0 < l) (hlL : l ≤ L)
    (hG : elliptic l L G) (hP : Continuous P)
    (hadd : ∀ X Y, F (X+Y) ≤ G X + P Y)
    (hu : ordinary_subsolution_rhs F U u f)
    (hv : ordinary_subsolution_rhs (fun X => -G (-X)) U v g)
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) :
    ordinary_subsolution_rhs P U (u+v) (f+g) := by
  refine ⟨hu.1, hu.2.1.add hv.2.1, ?_⟩
  intro x hx w hw W hW hm
  by_contra! h
  change P W < f x + g x at h
  obtain ⟨m, hgm, hmf⟩ := exists_between (show -g x < f x - P W by linarith only [h])
  have hsm : Continuous (fun c : ℝ => (2*c) • (1 : Sym n)) := by
    apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
    change Continuous (fun c : ℝ => (2*c) • (1 : Matrix (Fin n) (Fin n) ℝ))
    exact (continuous_const.mul continuous_id).smul continuous_const
  have hcont : Continuous (fun c : ℝ => m + P (W + (2*c) • (1 : Sym n))) :=
    continuous_const.add (hP.comp (continuous_const.add hsm))
  have hh : m + P (W + (2*(0 : ℝ)) • (1 : Sym n)) < f x := by
    simpa using (lt_sub_iff_add_lt.mp hmf)
  obtain ⟨c,hc,hcw⟩ := ((hcont.tendsto 0).eventually (gt_mem_nhds hh)).exists_gt
  let q := fun y : Point n => c * ‖y‖ ^ 2
  have hq : ContDiff ℝ 2 q := contDiff_const.mul (contDiff_id.norm_sq ℝ)
  obtain ⟨V,hV,ho,hxV⟩ := eventually_nhds_iff.mp ((hw.add hq.contDiffAt).eventually (by simp))
  have hd : ContDiffOn ℝ 2 (w+q) V := fun y hy => (hV y hy).contDiffWithinAt
  obtain ⟨A,hA,hK⟩ := exists_continuous_hessian ho hd
  have he := has_hessian_unique (hK x hxV) (has_hessian_add hW (has_hessian_quadratic c x))
  have ha : ContinuousAt (fun y => m + P (A y)) x :=
    continuousAt_const.add (hP.continuousAt.comp (hA.continuousAt (ho.mem_nhds hxV)))
  have hf' := hf.continuousAt (hu.1.mem_nhds hx)
  have hg' := hg.continuousAt (hu.1.mem_nhds hx)
  have hevt : ∀ᶠ y in 𝓝 x, y ∈ U ∧ y ∈ V ∧ -g y < m ∧ m + P (A y) < f y := by
    exact (hu.1.eventually_mem hx).and ((ho.eventually_mem hxV).and
      ((hg'.neg.eventually (gt_mem_nhds hgm)).and
        (ha.eventually_lt hf' (by rw [he]; exact hcw))))
  obtain ⟨D,hD,hop,hxd⟩ := eventually_nhds_iff.mp hevt
  have hshift : elliptic l L (fun X => G X - m) := by
    refine ⟨hG.1.sub continuous_const, fun X Y => ?_⟩
    simp only [sub_sub_sub_cancel_right]
    exact hG.2 X Y
  have hleft : ordinary_subsolution (fun X => G X - m) D (u - (w+q)) := by
    refine ⟨hop, (hu.2.1.mono (fun y hy => (hD y hy).1)).sub
      (hd.continuousOn.mono (fun y hy => (hD y hy).2.1)), ?_⟩
    intro y hy t ht T hT hmax
    obtain ⟨hyU,hyV,_,hineq⟩ := hD y hy
    have htest := hu.2.2 y hyU (t+(w+q)) (ht.add (hV y hyV)) _
      (has_hessian_add hT (hK y hyV))
    rw [← sub_sub, sub_right_comm] at htest
    have hres := htest ((hmax.isLocalMax (hop.mem_nhds hy)).isLocalMaxOn U)
    linarith only [hres,hineq,hadd T (A y)]
  have hright : ordinary_subsolution (fun X => -(G (-X) - m)) D v := by
    refine ⟨hop,hv.2.1.mono (fun y hy => (hD y hy).1),?_⟩
    intro y hy t ht T hT hmax
    obtain ⟨hyU,_,hm',_⟩ := hD y hy
    have ht' := hv.2.2 y hyU t ht T hT ((hmax.isLocalMax (hop.mem_nhds hy)).isLocalMaxOn U)
    linarith only [ht',hm']
  have ht := pucci_subsolution_of_dual_sum hn hl hlL hshift hleft hright
  have hres := ht.2.2 x hxd (-q) hq.neg.contDiffAt _
    (has_hessian_neg (has_hessian_quadratic c x))
  rw [show u - (w+q) + v - -q = u + v - w by abel] at hres
  have hnonneg := hres ((hm.isLocalMax (hu.1.mem_nhds hx)).isLocalMaxOn D)
  rw [pucci_neg] at hnonneg
  have hp := (in_family_pucci_min (n := n) hl hlL)
  have hs := elliptic_shift_lower hp.1 0 (show 0 ≤ 2*c by positivity)
  rw [zero_add, hp.2, sub_zero] at hs
  exact (lt_of_lt_of_le (show 0 < l * (2*c*n) by positivity) hs).not_ge
    (neg_nonneg.mp hnonneg)

theorem ordinary_subsolution_min_add_rhs (hn : 0 < n) (hl : 0 < l) (hlL : l ≤ L)
    (hu : ordinary_subsolution_rhs (pucci l L) U u f)
    (hv : ordinary_subsolution_rhs (pucci l L) U v g)
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) :
    ordinary_subsolution_rhs (pucci l L) U (u+v) (f+g) := by
  refine sum_test hn hl hlL (in_family_pucci_max hl hlL).1
    (in_family_pucci_min hl hlL).1.1 ?_ hu ?_ hf hg
  · intro X Y
    have h := pucci_max_sub_le hlL (-Y) (-(X+Y))
    rw [show -Y - -(X+Y) = X by abel, pucci_neg, pucci_neg] at h
    linarith
  · simpa only [pucci_neg, neg_neg]

theorem ordinary_subsolution_min_add (hn : 0 < n) (hl : 0 < l) (hlL : l ≤ L)
    (hu : ordinary_subsolution (pucci l L) U u)
    (hv : ordinary_subsolution (pucci l L) U v) :
    ordinary_subsolution (pucci l L) U (u+v) := by
  have h := ordinary_subsolution_min_add_rhs (f := 0) (g := 0) hn hl hlL hu hv
    (continuous_const.continuousOn) (continuous_const.continuousOn)
  rw [add_zero] at h
  exact h

theorem pucci_difference_rhs (hn : 0 < n) (hl : 0 < l) (hlL : l ≤ L)
    (hF : elliptic l L F)
    (hu : ordinary_subsolution_rhs F U u f)
    (hv : ordinary_supersolution_rhs F U v g)
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) :
    ordinary_subsolution_rhs (pucci L l) U (u-v) (f-g) := by
  rw [sub_eq_add_neg, sub_eq_add_neg f g]
  refine sum_test hn hl hlL hF (in_family_pucci_max hl hlL).1.1 ?_ hu
    (ordinary_subsolution_rhs_dual hv) hf hg.neg
  intro X Y
  have h := (hF.2 (X+Y) X).2
  rw [add_sub_cancel_left] at h
  linarith

end EndpointFN.Foundation
end
