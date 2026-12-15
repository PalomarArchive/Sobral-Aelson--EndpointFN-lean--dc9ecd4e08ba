module

public import EndpointFN.Foundation.PerronRhsBasic
public import Mathlib.Topology.Algebra.Support
import EndpointFN.Analysis.Excess
import EndpointFN.Foundation.LocalSourceTransfer
import EndpointFN.Foundation.RhsOrder
import EndpointFN.Foundation.PucciFamily
import EndpointFN.Foundation.ClassicalContact
import EndpointFN.Foundation.Quadratic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-! # Summation of local source transfers

Cut off the source to each ball of radius 4r, preserving its values on the
concentric ball of radius 7r/2. The compensating continuous source is supported
in the ball of radius 15r. Addition of maximal Pucci supersolutions then gives
an overlap bound for the entire correction.
-/

public section

open Set Metric MeasureTheory
open scoped ENNReal

namespace EndpointFN.Foundation

variable {n : ℕ} {l L : ℝ} {U : Set (Point n)}

/-- Finite superposition, including the empty sum on an open domain. -/
theorem ordinary_supersolution_max_finset_sum_rhs {ι : Type*} (hn : 0 < n)
    (hl : 0 < l) (hlL : l ≤ L) (hU : IsOpen U) (I : Finset ι)
    {m g : ι → Point n → ℝ}
    (hm : ∀ i ∈ I, ordinary_supersolution_rhs (pucci L l) U (m i) (g i))
    (hg : ∀ i ∈ I, ContinuousOn (g i) U) :
    ordinary_supersolution_rhs (pucci L l) U (∑ i ∈ I, m i) (∑ i ∈ I, g i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    refine ⟨hU, continuousOn_const, ?_⟩
    intro y hy v hv H hH ht
    have hzero : has_hessian (0 : Point n → ℝ) y 0 := by
      simpa only [mul_zero, zero_smul, zero_mul, Pi.zero_def] using has_hessian_quadratic 0 y
    have hF := in_family_pucci_max (n := n) hl hlL
    exact ((elliptic_contact hF.1 hl.le hzero hH).2 (ht.isLocalMin (hU.mem_nhds hy))).trans hF.2.le
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hsub := Finset.subset_insert i I
    have him := Finset.mem_insert_self i I
    have hgI := fun j hj => hg j (hsub hj)
    apply ordinary_supersolution_max_add_rhs hn hl hlL (hm i him)
      (ih (fun j hj => hm j (hsub hj)) hgI) (hg i him)
    rw [Finset.sum_fn]
    exact continuousOn_finsetSum I hgI

/-- A local correction for a general continuous source. The removed amount s
agrees with f on the inner ball. Its compensating source w is bounded pointwise
by a constant times the indicator of the enlarged closed ball. -/
theorem exists_transfer_on_ball (hn : 2 ≤ n) (hl : 0 < l) (hlL : l ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (Point n)) (f : Point n → ℝ) (x : Point n) (r t : ℝ),
      IsOpen U → Continuous f → (∀ y, 0 ≤ f y) → 0 < t → 0 < r →
      closedBall x (10 * r) ⊆ U →
      (eLpNorm f n (volume.restrict (ball x (10 * r)))).toReal ≤ t * r →
      ∃ w s m : Point n → ℝ, Continuous w ∧ HasCompactSupport w ∧ (∀ y, 0 ≤ w y) ∧
        (∀ y, w y ≤ C * t * (closedBall x (15 * r)).indicator (fun _ => (1 : ℝ)) y) ∧
        Continuous s ∧ (∀ y, 0 ≤ s y) ∧ (∀ y ∈ ball x (7 / 2 * r), s y = f y) ∧
        ContinuousOn m (closure U) ∧ (∀ y, m y ≤ 0) ∧ (∀ y ∈ frontier U, m y = 0) ∧
        ordinary_supersolution_rhs (pucci L l) U m (fun y => -s y + w y) := by
  obtain ⟨C, hC, htransfer⟩ := exists_local_source_transfer hn hl hlL
  refine ⟨C, hC, ?_⟩
  intro U f x r t hU hf hfpos ht hr hsub hnorm
  let θ : ContDiffBump x := ⟨7 / 2 * r, 4 * r, by positivity, by linarith only [hr]⟩
  let χ : ContDiffBump x := ⟨10 * r, 15 * r, by positivity, by linarith only [hr]⟩
  let s := fun y => θ y * f y
  let w := fun y => C * t * χ y
  have hs : Continuous s := θ.continuous.mul hf
  have hspos (y) : 0 ≤ s y := mul_nonneg θ.nonneg (hfpos y)
  have hsle (y) : s y ≤ f y :=
    (mul_le_mul_of_nonneg_right θ.le_one (hfpos y)).trans_eq (one_mul _)
  have hsupp (y) (_ : y ∈ closure U) (hy : y ∉ closedBall x (4 * r)) : s y = 0 := by
    have hdist : θ.rOut ≤ dist y x := (lt_of_not_ge (mt mem_closedBall.mpr hy)).le
    unfold s
    rw [θ.zero_of_le_dist hdist, zero_mul]
  have hR : 0 < 10 * r := by positivity
  have : IsFiniteMeasure (volume.restrict (ball x (10 * r))) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hmem : MemLp f n (volume.restrict (ball x (10 * r))) :=
    (Analysis.memLp_top_ball hR hf.continuousOn).mono_exponent le_top
  have hsnorm : (eLpNorm s (ENNReal.ofReal (n : ℝ))
      (volume.restrict (ball x (10 * r)))).toReal ≤ t * r := by
    rw [ENNReal.ofReal_natCast]
    refine le_trans (ENNReal.toReal_mono hmem.eLpNorm_ne_top
      (eLpNorm_mono hs.aestronglyMeasurable ?_)) hnorm
    intro y
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hspos y), abs_of_nonneg (hfpos y)]
    exact hsle y
  obtain ⟨m, hmc, hm, hout, hm'⟩ := htransfer U x r t s χ hU hr ht hsub hs.continuousOn
    (fun y _ => hspos y) hsupp hsnorm χ.continuous.continuousOn (fun _ _ => χ.nonneg)
    (fun _ hy => χ.one_of_mem_closedBall hy)
  refine ⟨w, s, m, continuous_const.mul χ.continuous,
    HasCompactSupport.mul_left (f := fun _ => C * t) χ.hasCompactSupport,
    fun _ => mul_nonneg (mul_pos hC ht).le χ.nonneg, ?_, hs, hspos, ?_, hmc, hm, ?_, hm'⟩
  · intro y
    apply mul_le_mul_of_nonneg_left _ (mul_pos hC ht).le
    by_cases hy : y ∈ closedBall x (15 * r)
    · rw [indicator_of_mem hy]
      exact χ.le_one
    · have hdist : χ.rOut ≤ dist y x := (lt_of_not_ge (mt mem_closedBall.mpr hy)).le
      rw [indicator_of_notMem hy]
      exact (χ.zero_of_le_dist hdist).le
  · intro y hy
    unfold s
    rw [θ.one_of_mem_closedBall (ball_subset_closedBall hy), one_mul]
  · intro y hy
    apply hout y
    intro hyB
    exact hy.2 (hU.interior_eq.symm ▸ hsub (ball_subset_closedBall hyB))

/-- Covering the superlevel set removes at least the excess over T. Overlap
only enters through the enlarged-ball bound for the added source w. -/
theorem exists_transfer_from_cover (hn : 2 ≤ n) (hl : 0 < l) (hlL : l ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (Point n)) (f : Point n → ℝ) (t T : ℝ)
      (I : Finset (Point n)) (r : Point n → ℝ), IsOpen U → Continuous f →
      (∀ y, 0 ≤ f y) → 0 < t → 0 < T →
      (∀ x ∈ I, 0 < r x ∧ closedBall x (10 * r x) ⊆ U ∧
        (eLpNorm f n (volume.restrict (ball x (10 * r x)))).toReal ≤ t * r x) →
      {y | T ≤ f y} ⊆ ⋃ x ∈ I, ball x (7 / 2 * r x) →
      ∃ w m : Point n → ℝ, Continuous w ∧ HasCompactSupport w ∧ (∀ y, 0 ≤ w y) ∧
        (∀ y, w y ≤ C * t * ∑ x ∈ I, (closedBall x (15 * r x)).indicator (fun _ => (1 : ℝ)) y) ∧
        ContinuousOn m (closure U) ∧ (∀ y, m y ≤ 0) ∧ (∀ y ∈ frontier U, m y = 0) ∧
        ordinary_supersolution_rhs (pucci L l) U m (fun y => -f y + min (f y) T + w y) := by
  obtain ⟨C, hC, hball⟩ := exists_transfer_on_ball hn hl hlL
  refine ⟨C, hC, ?_⟩
  intro U f t T I r hU hf hfpos ht hT hdata hcover
  have hlocal (x) (hx : x ∈ I) := hball U f x (r x) t hU hf hfpos ht
    (hdata x hx).1 (hdata x hx).2.1 (hdata x hx).2.2
  choose! w s m hwc hwk hwpos hwbd hsc hspos hsone hmc hm hmb hmr using hlocal
  let g := fun x y => -s x y + w x y
  have hgc (x) (hx : x ∈ I) : ContinuousOn (g x) U :=
    ((hsc x hx).neg.add (hwc x hx)).continuousOn
  have hsum := ordinary_supersolution_max_finset_sum_rhs (by omega : 0 < n)
    hl hlL hU I hmr hgc
  refine ⟨∑ x ∈ I, w x, ∑ x ∈ I, m x, ?_, HasCompactSupport.finset_sum hwk,
    ?_, ?_, ?_, ?_, ?_, hU, hsum.2.1, ?_⟩
  · rw [Finset.sum_fn]
    exact continuous_finsetSum I hwc
  · intro y
    rw [Finset.sum_apply]
    exact Finset.sum_nonneg fun x hx => hwpos x hx y
  · intro y
    rw [Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_le_sum fun x hx => hwbd x hx y
  · rw [Finset.sum_fn]
    exact continuousOn_finsetSum I hmc
  · intro y
    rw [Finset.sum_apply]
    exact Finset.sum_nonpos fun x hx => hm x hx y
  · intro y hy
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun x hx => hmb x hx y hy
  intro y hy v hv H hH htest
  apply (hsum.2.2 y hy v hv H hH htest).trans
  change (∑ x ∈ I, g x) y ≤ -f y + min (f y) T + (∑ x ∈ I, w x) y
  simp only [Finset.sum_apply, g, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have hpos (x) (hx : x ∈ I) : 0 ≤ s x y := hspos x hx y
  rcases le_total T (f y) with h | h
  · obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp (hcover h)
    have hle : f y ≤ ∑ i ∈ I, s i y :=
      (hsone x hx y hyx).symm.trans_le (Finset.single_le_sum hpos hx)
    rw [min_eq_right h]
    linarith only [hle, hT]
  · rw [min_eq_left h]
    linarith only [Finset.sum_nonneg hpos]

end EndpointFN.Foundation

end
