module

public import EndpointFN.Foundation.PerronRhsBasic
public import EndpointFN.Foundation.SupConvolution
public import EndpointFN.Foundation.SymmetricJet
import EndpointFN.Foundation.PerronTranslation
import EndpointFN.Foundation.PeanoSign
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Tactic.Linarith

/-! # Approximation above a boundary bound

Maximize over the closed ball itself. If the envelope exceeds the boundary
bound, every maximizing point is interior. This gives the upper test inequality
on the requisite open set. Uniform continuity of the source controls its change
under the translation from a contact to a maximizing point.
-/

public section

open Set Metric Filter
open scoped Topology RealInnerProductSpace

namespace EndpointFN.Foundation

variable {n : ℕ} {F : Sym n → ℝ} {x : Point n} {U : Set (Point n)}
  {u g : Point n → ℝ} {ε δ r b : ℝ}

/-- The upper Peano inequality with continuous right-hand side follows by
freezing any strict lower bound on the source in a neighborhood. -/
theorem peano_subsolution_sign_rhs (hF : Continuous F)
    (hu : ordinary_subsolution_rhs F U u g) (hg : ContinuousOn g U)
    (hx : x ∈ U) (p : Point n) {A : Point n →L[ℝ] Point n}
    (hA : ∀ v w, ⟪A v, w⟫ = ⟪A w, v⟫)
    (hr : ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝 x,
      u y - u x - ⟪p, y - x⟫ - (1 / 2 : ℝ) * ⟪A (y - x), y - x⟫ ≤ ε * ‖y - x‖ ^ 2) :
    g x ≤ F (matrixOfSymmetric A hA) := by
  by_contra! hlt
  obtain ⟨m, hm, hmx⟩ := exists_between hlt
  have hopen := hg.isOpen_inter_preimage hu.1 (isOpen_Ioi (a := m))
  have hs := ordinary_subsolution_shift_of_rhs (restrict_ordinary_subsolution_rhs hu
    hopen inter_subset_left) (m := m) (fun _ hy => le_of_lt hy.2)
  have h := peano_subsolution_sign (hF.sub continuous_const) hs ⟨hx, hmx⟩ p hA hr
  exact hm.not_ge (sub_nonneg.mp h)

/-- Approximate from above with error at most ε. Above the boundary bound the
approximation is an ordinary subsolution with a prescribed loss δ in the source. -/
theorem exists_semiconvex_subsolution_rhs_above (hr : 0 < r)
    (hu : ContinuousOn u (closedBall x r)) (hg : ContinuousOn g (closedBall x r))
    (hs : ordinary_subsolution_rhs F (ball x r) u g)
    (hb : ∀ y ∈ sphere x r, u y ≤ b) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (q : Point n → ℝ) (c : ℝ), 0 < c ∧ ConvexOn ℝ univ q ∧
      (∀ y ∈ closedBall x r, u y ≤ q y - c * ‖y‖ ^ 2 ∧ q y - c * ‖y‖ ^ 2 ≤ u y + ε) ∧
      ordinary_subsolution_rhs F (ball x r ∩ {y | b < q y - c * ‖y‖ ^ 2})
        (fun y => q y - c * ‖y‖ ^ 2) (fun y => g y - δ) := by
  let K := closedBall x r
  have hK := isCompact_closedBall x r
  have hne : K.Nonempty := ⟨x, mem_closedBall_self hr.le⟩
  obtain ⟨ρ, hρ, huc⟩ :=
    Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hg) δ hδ
  obtain ⟨c, hc, hnear⟩ := exists_sup_convolution_penalty hK hne hu hρ hε
  let cost := fun y z => u z - c * ‖z - y‖ ^ 2
  let w := fun y => sSup (Set.image (cost y) K)
  have hcost (y) : ContinuousOn (cost y) K := hu.sub (by fun_prop)
  have hle (y) (z) (hz : z ∈ K) : u z - c * ‖z - y‖ ^ 2 ≤ w y :=
    le_csSup (hK.bddAbove_image (hcost y)) (mem_image_of_mem (cost y) hz)
  have hatt (y) : ∃ z ∈ K, w y = u z - c * ‖z - y‖ ^ 2 := by
    obtain ⟨z, hz, he⟩ := (hK.image_of_continuousOn (hcost y)).sSup_mem (hne.image (cost y))
    exact ⟨z, hz, he.symm⟩
  have hself (y) (hy : y ∈ K) : u y ≤ w y := by
    simpa only [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, sub_zero]
      using hle y y hy
  have hq := convexOn_sup_convolution hle hatt
  refine ⟨fun y => w y + c * ‖y‖ ^ 2, c, hc, hq, ?_, ?_⟩
  · intro y hy
    rw [add_sub_cancel_right]
    obtain ⟨z, hz, he⟩ := hatt y
    have hyw := hself y hy
    exact ⟨hyw, he.trans_le (hnear y hy z hz (hyw.trans_eq he)).2⟩
  have hw : Continuous w := by
    have hcont := continuousOn_univ.mp (hq.continuousOn isOpen_univ)
    have hw' : Continuous (fun y => w y + c * ‖y‖ ^ 2 - c * ‖y‖ ^ 2) :=
      hcont.sub (continuous_const.mul (continuous_norm.pow 2))
    simpa only [add_sub_cancel_right] using hw'
  have hopen : IsOpen (ball x r ∩ {y | b < w y}) :=
    isOpen_ball.inter (isOpen_lt continuous_const hw)
  simp only [add_sub_cancel_right]
  refine ⟨hopen, hw.continuousOn, ?_⟩
  intro y hy v hv H hH hm
  obtain ⟨z, hz, he⟩ := hatt y
  have hyK := ball_subset_closedBall hy.1
  have hd := (hnear y hyK z hz ((hself y hyK).trans_eq he)).1
  have hzi : z ∈ ball x r := by
    apply mem_ball.mpr
    refine lt_of_le_of_ne (mem_closedBall.mp hz) ?_
    intro h
    have hzb := hb z (mem_sphere.mpr h)
    exact (show b < w y from hy.2).not_ge (he.trans_le
      ((sub_le_self _ (mul_nonneg hc.le (sq_nonneg _))).trans hzb))
  have hzm : z ∈ ball x r ∩ ball y ρ := ⟨hzi, by rwa [mem_ball, dist_eq_norm]⟩
  have hshift := ordinary_subsolution_shift_of_rhs
    (restrict_ordinary_subsolution_rhs hs (isOpen_ball.inter isOpen_ball) inter_subset_left)
    (m := g y - δ) (by
      intro t ht
      have ht' : t ∈ ball x r ∩ ball y ρ := ht
      have hg' := huc t (ball_subset_closedBall ht'.1) y hyK (mem_ball.mp ht'.2)
      rw [Real.dist_eq] at hg'
      linarith only [(abs_lt.mp hg').1])
  let a := z - y
  have heq : y + a = z := add_sub_cancel _ _
  have ht := ordinary_subsolution_translate hshift a (c * ‖a‖ ^ 2)
  have hyt : y ∈ (Homeomorph.addRight a) ⁻¹' (ball x r ∩ ball y ρ) := by
    change y + a ∈ ball x r ∩ ball y ρ
    rwa [heq]
  apply sub_nonneg.mp
  apply ht.2.2 y hyt v hv H hH
  have hm' := hm.isLocalMax (hopen.mem_nhds hy)
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds hm'] with t hmem hmax
  have hta : t + a ∈ ball x r ∩ ball y ρ := hmem
  have hcostle : u (t + a) - c * ‖a‖ ^ 2 ≤ w t := by
    simpa only [add_sub_cancel_left] using hle t (t + a) (ball_subset_closedBall hta.1)
  change u (t + a) - c * ‖a‖ ^ 2 - v t ≤ u (y + a) - c * ‖a‖ ^ 2 - v y
  rw [heq, show u z - c * ‖a‖ ^ 2 = w y from he.symm]
  exact (sub_le_sub hcostle le_rfl).trans hmax

end EndpointFN.Foundation

end
