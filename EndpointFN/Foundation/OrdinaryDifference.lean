module

public import EndpointFN.Foundation.PerronBasic
public import EndpointFN.Frozen.InFamily
import EndpointFN.Foundation.SemiconvexJet
import EndpointFN.Foundation.ContactComparison
import EndpointFN.Foundation.StrictComparison
import EndpointFN.Foundation.PeanoSign
import EndpointFN.Foundation.PucciFamily
import EndpointFN.Foundation.SupConvolution
import EndpointFN.Foundation.SmoothABPDual
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # The Pucci upper inequality for differences of ordinary solutions

Approximate the two upper subsolutions independently. The simultaneous
full-measure set provides both expansions and inequalities at the same point.
The boundary error tends to zero without controlling either semiconvexity constant.
-/

public section

open Set Filter Metric MeasureTheory PLaplacian
open scoped Topology RealInnerProductSpace

namespace EndpointFN.Foundation

variable {n : ℕ} {l L : ℝ} {F : Sym n → ℝ} {U : Set (Point n)}
  {u v w q t : Point n → ℝ} {x : Point n} {r c d b : ℝ} {W : Point n → Sym n}

private theorem semiconvex_sum_le (hn : 0 < n) (hl : 0 < l) (hlL : l ≤ L)
    (hF : elliptic l L F) (hr : 0 < r)
    (hq : ConvexOn ℝ univ q) (ht : ConvexOn ℝ univ t) (hc : 0 < c) (hd : 0 < d)
    (hu : ordinary_subsolution F (ball x r) (fun y => q y - c * ‖y‖^2))
    (hv : ordinary_subsolution (fun X => -F (-X)) (ball x r) (fun y => t y - d * ‖y‖^2))
    (hw : ContDiff ℝ 2 w) (hW : ∀ z, has_hessian w z (W z))
    (hneg : ∀ z ∈ ball x r, pucci L l (W z) ≤ 0)
    (hb : ∀ y ∈ sphere x r, q y - c * ‖y‖^2 + (t y - d * ‖y‖^2) - w y ≤ b) :
    q x - c * ‖x‖^2 + (t x - d * ‖x‖^2) - w x ≤ b := by
  let s := fun y => q y - c * ‖y‖^2
  let a := fun y => t y - d * ‖y‖^2
  let P := fun y => subgradSel q y - (2*c) • y
  let Q := fun y => subgradSel t y - (2*d) • y
  have hsc : Continuous s := (convex_continuous hq).sub (continuous_const.mul (continuous_norm.pow 2))
  have hac : Continuous a := (convex_continuous ht).sub (continuous_const.mul (continuous_norm.pow 2))
  refine center_le_of_ae_peano (P := P + Q) (u := s + a) hn hl (in_family_pucci_max hl hlL).1
    hr (hsc.add hac).continuousOn (add_pos hc hd).le ?_ ?_ hw hW hneg hb
  · intro y _ z _
    simp only [Pi.add_apply, P, Q, s, a, inner_add_left]
    linarith only [semiconvex_lower_support hq c y z, semiconvex_lower_support ht d y z]
  filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae (ae_semiconvex_jet hq c),
    ae_restrict_of_ae (ae_semiconvex_jet ht d)] with y hy hyq hyt
  obtain ⟨A, hdA, hA, h₁⟩ := hyq
  obtain ⟨B, hdB, hB, h₂⟩ := hyt
  have hAB (v z : Point n) : ⟪(A+B) v,z⟫ = ⟪(A+B) z,v⟫ := by
    simp only [add_apply, inner_add_left, hA v z, hB v z]
  refine ⟨A+B, hdA.add hdB, hAB, ?_, ?_⟩
  · have hg := peano_subsolution_sign hF.1 hu hy (P y) hA
      (fun ε hε => (h₁ ε hε).mono fun _ h => (abs_le.mp h).2)
    have hf' : Continuous (fun X => -F (-X)) := (hF.1.comp continuous_id.neg).neg
    have hg' := peano_subsolution_sign hf' hv hy (Q y) hB
      (fun ε hε => (h₂ ε hε).mono fun _ h => (abs_le.mp h).2)
    have he : matrixOfSymmetric (A+B) hAB =
        matrixOfSymmetric A hA - -matrixOfSymmetric B hB := by
      rw [sub_neg_eq_add]
      apply Subtype.ext
      apply Matrix.ext
      intro i j
      rw [matrixOfSymmetric_apply, add_apply, inner_add_left]
      rfl
    rw [he]
    exact (sub_nonneg.mpr ((neg_nonneg.mp hg').trans hg)).trans (hF.2 _ _).2
  · intro ε hε
    filter_upwards [h₁ _ (half_pos hε), h₂ _ (half_pos hε)] with z hz hz'
    simp only [Pi.add_apply, add_apply, inner_add_left, s, a, P, Q]
    obtain ⟨ha, hb'⟩ := abs_le.mp hz
    obtain ⟨hc', hd'⟩ := abs_le.mp hz'
    apply abs_le.mpr
    constructor <;> linarith only [ha, hb', hc', hd']

theorem pucci_subsolution_of_dual_sum (hn : 0 < n) (hl : 0 < l) (hlL : l ≤ L)
    (hF : elliptic l L F)
    (hu : ordinary_subsolution F U u)
    (hv : ordinary_subsolution (fun X => -F (-X)) U v) :
    ordinary_subsolution (pucci L l) U (u + v) := by
  refine ordinary_subsolution_of_ball_comparison (in_family_pucci_max hl hlL).1.1
    hu.1 (hu.2.1.add hv.2.1) ?_
  intro x r hr hB w W hw hW hneg b hb
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨q, c, hc, hq, huq, hs⟩ := exists_semiconvex_subsolution hu hr hB (half_pos hε)
  obtain ⟨t, d, hd, ht, hvt, ha⟩ := exists_semiconvex_subsolution hv hr hB (half_pos hε)
  have hx := mem_closedBall_self (x := x) hr.le
  apply le_trans (sub_le_sub (add_le_add (huq x hx).1 (hvt x hx).1) (le_refl (w x)))
  refine semiconvex_sum_le hn hl hlL hF hr hq ht hc hd hs ha hw hW hneg ?_
  intro y hy
  have hys : u y + v y - w y ≤ b := hb y hy
  linarith only [hys, (huq y (sphere_subset_closedBall hy)).2, (hvt y (sphere_subset_closedBall hy)).2]

end EndpointFN.Foundation
end
