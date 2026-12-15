module

public import EndpointFN.Foundation.LpSubsolution
public import EndpointFN.Frozen.InFamily
import EndpointFN.Foundation.ContinuousComparison
import EndpointFN.Foundation.ContinuousSourceCorrection
import EndpointFN.Foundation.Maximum
import EndpointFN.Foundation.Viscosity
import EndpointFN.Foundation.PucciSupport
import EndpointFN.Foundation.RhsComparison
import EndpointFN.Foundation.RoughABP
import EndpointFN.Foundation.StrictBallDrop

/-! # Difference of two solutions with arbitrary Lᵖ right-hand sides

The correction for the second datum gives the same continuous intermediate
source on both sides. A strict contact would imply a fixed quadratic drop
on a smaller ball, while the two corrections can be made arbitrarily small.
-/

public section

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology

namespace EndpointFN.Foundation

theorem lp_pucci_difference {n : ℕ} {l L p : ℝ} {F : Sym n → ℝ}
    {f g u v : Point n → ℝ} (hn : 2 ≤ n) (hl : 0 < l) (hlL : l ≤ L)
    (hp : (n : ℝ) ≤ p) (hF : in_family l L F)
    (_hf : MemLp f (ENNReal.ofReal p) (volume.restrict (ball 0 1)))
    (hg : MemLp g (ENNReal.ofReal p) (volume.restrict (ball 0 1)))
    (hu : lp_solution p F (ball 0 1) u f) (hv : lp_solution p F (ball 0 1) v g) :
    lp_subsolution p (pucci L l) (ball 0 1) (u-v) (f-g) := by
  refine ⟨hu.1,isOpen_ball,hu.2.2.1.sub hv.2.2.1,?_⟩
  intro V hV hVU φ T hφ ε hε hbad x hx hm
  have hmax : ∀ᶠ y in 𝓝 x, y ∈ V ∧ (u-v-φ) y ≤ (u-v-φ) x :=
    (hV.eventually_mem hx).and (hm.isLocalMax (hV.mem_nhds hx))
  obtain ⟨r,hr,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hmax
  have hsub : closedBall x r ⊆ V := fun y hy => (hball hy).1
  have hB := ball_subset_closedBall.trans hsub
  have hL := hl.trans_le hlL
  have hn' : 0 < n := by omega
  let e := ε / (2*L*n) * r^2
  have he : 0 < e := by unfold e; positivity
  obtain ⟨K,hK,hbar⟩ := exists_strong_barriers hn hl hlL hp
  obtain ⟨a,B,ha,hBc,hBb,H,hBtest,hH⟩ :=
    exists_continuous_source_correction hn hp hK hbar hg (show 0 < e/4 by positivity)
  have htest := sobolev_test_add hφ (restrict_sobolev_test hBtest hV hVU)
  have hleft : ordinary_subsolution_rhs F V (u - (fun y => φ y + B y)) (fun y => a y + ε) := by
    apply ordinary_rhs_sub_barrier hF.1 (lp_subsolution_of_solution hu) hVU htest
      (ha.add continuous_const).continuousOn
    filter_upwards [hbad, ae_restrict_of_ae_restrict_of_subset hVU hH] with y hy hby
    simp only [Pi.sub_apply] at hy
    apply (pucci_triangle hlL (T y) (H y)).trans
    change _ ≤ f y - (a y + ε)
    linarith only [hy,hby,neg_le_abs (g y - a y)]
  have hright : ordinary_supersolution_rhs F V (v+B) a := by
    apply ordinary_rhs_add_barrier hF.1 hv hVU (restrict_sobolev_test hBtest hV hVU)
      ha.continuousOn
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hVU hH] with y hby
    linarith only [hby,le_abs_self (g y - a y)]
  let w := (u - (fun y => φ y + B y)) - (v+B)
  have hw : ordinary_subsolution_rhs (pucci L l) (ball x r) w (fun _ => ε) := by
    have hd := pucci_difference_rhs hn' hl hlL hF.1 hleft hright
      (ha.add continuous_const).continuousOn ha.continuousOn
    rw [show (fun y => a y + ε) - a = (fun _ => ε) by funext y; simp] at hd
    exact restrict_ordinary_subsolution_rhs hd isOpen_ball hB
  have hwc : ContinuousOn w (closedBall x r) :=
    (hleft.2.1.sub hright.2.1).mono hsub
  have hwval (y) : w y = (u-v-φ) y - 2*B y := by
    simp only [w,Pi.sub_apply,Pi.add_apply]
    ring
  have hdrop : w x ≤ (u-v-φ) x - e := by
    apply strict_ball_drop hn' hl hlL hε hr hwc hw
    intro y hy
    rw [hwval]
    have hcy := sphere_subset_closedBall hy
    exact (sub_le_self _ (mul_nonneg (by norm_num)
      (hBb y (hVU (hsub hcy))).1)).trans (hball hcy).2
  rw [hwval] at hdrop
  linarith only [hdrop, (hBb x (hVU hx)).2,he]

end EndpointFN.Foundation
end
