module

public import EndpointFN.Frozen.SobolevTest
public import EndpointFN.Frozen.HasHessian
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import EndpointFN.Foundation.Hessian
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Interior derivatives of mollified Sobolev tests

We truncate the function and the weak derivatives to a compact set L. This makes
each convolution global. Derivatives are identified only where the translated
kernel is supported inside L. No derivative identity is assumed for a truncation
across its boundary.

The reflected test computation follows the argument credited in NOTICE.md.
-/

public section

open MeasureTheory Set Metric Filter
open scoped ContDiff Convolution Topology

namespace EndpointFN.Foundation

variable {n : ℕ} {p : ℝ} {U L K : Set (Point n)} {v w η : Point n → ℝ}
  {x : Point n} {i : Fin n} {H : Point n → Sym n}

private theorem integral_indicator_mul_eq_of_tsupport_subset (hU : IsOpen U)
    (hL : IsCompact L) (hLU : L ⊆ U) (v : Point n → ℝ) {g : Point n → ℝ}
    (hg : tsupport g ⊆ L) :
    (∫ y, L.indicator v y * g y) = ∫ y in U, v y * g y := by
  have hi : (fun y => L.indicator v y * g y) = L.indicator (fun y => v y * g y) :=
    funext fun _ => (indicator_mul_left L v g).symm
  rw [hi, integral_indicator hL.measurableSet]
  symm
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet hLU
  intro y hy
  rw [image_eq_zero_of_notMem_tsupport (mt (@hg y) hy.2), mul_zero]

/-- A coordinate derivative may be transferred to the weak derivative on U
when the reflected kernel at x has support in the compact truncation L. -/
theorem fderiv_convolution_of_weak_partial (hvw : weak_partial U v w i)
    (hL : IsCompact L) (hLU : L ⊆ U) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (hs : ∀ y, η (x - y) ≠ 0 → y ∈ L) :
    fderiv ℝ (fun z => ∫ y, L.indicator v y * η (z - y)) x (EuclideanSpace.single i 1) =
      ∫ y, L.indicator w y * η (x - y) := by
  have ht : tsupport (fun y => η (x - y)) ⊆ L :=
    closure_minimal (fun y hy => hs y hy) hL.isClosed
  have htest := hvw.2.2.2 (fun y => η (x - y)) (hη.comp (contDiff_const.sub contDiff_id))
    (hc.comp_homeomorph (Homeomorph.subLeft x)) (ht.trans hLU)
  rw [← integral_indicator_mul_eq_of_tsupport_subset hvw.1 hL hLU v
      ((tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans ht),
    ← integral_indicator_mul_eq_of_tsupport_subset hvw.1 hL hLU w ht] at htest
  have hd (y : Point n) : fderiv ℝ (fun z => η (x - z)) y = -fderiv ℝ η (x - y) := by
    have h := (hη.differentiable (by simp)).differentiableAt.hasFDerivAt.comp y
      ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
    convert! h.fderiv using 1
    ext a
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, zero_sub,
      map_neg, neg_apply, Pi.sub_apply, id_eq]
  simp only [hd, neg_apply, mul_neg, integral_neg] at htest
  let B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hvL : Integrable (L.indicator v) :=
    (integrable_indicator_iff hL.measurableSet).mpr (hvw.2.1.integrableOn_compact_subset hLU hL)
  have hη₁ : ContDiff ℝ 1 η := hη.of_le (by simp)
  have hF := hc.hasFDerivAt_convolution_right B hvL.locallyIntegrable hη₁ x
  change fderiv ℝ (L.indicator v ⋆[B, volume] η) x (EuclideanSpace.single i 1) = _
  rw [hF.fderiv, convolution_precompR_apply B hvL.locallyIntegrable (hc.fderiv ℝ)
    (hη₁.continuous_fderiv one_ne_zero)]
  exact neg_injective htest

/-- A smooth compact kernel gives a globally smooth approximation after truncation. -/
theorem contDiff_convolution_indicator (hv : ContinuousOn v L) (hL : IsCompact L)
    (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) :
    ContDiff ℝ ∞ (fun z => ∫ y, L.indicator v y * η (z - y)) := by
  have hvL : Integrable (L.indicator v) :=
    (integrable_indicator_iff hL.measurableSet).mpr (hv.integrableOn_compact hL)
  let B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  exact hc.contDiff_convolution_right B hvL.locallyIntegrable hη

/-- On K, the classical Hessian of the convolution is the convolution of the
weak Hessian entries. The buffer ensures that the first derivative formula
holds on a whole neighborhood before taking the second derivative. -/
theorem hessian_convolution_indicator (hv : sobolev_test p U v H)
    {r : ℝ} (hr : 0 < r) (hL : IsCompact L) (hLU : L ⊆ U)
    (hx : x ∈ K) (hKL : cthickening r K ⊆ L)
    (φ : ContDiffBump (0 : Point n)) (hφ : φ.rOut < r / 2)
    {A : Sym n} (hA : has_hessian
      (fun z => ∫ y, L.indicator v y * φ.normed volume (z - y)) x A) (i j : Fin n) :
    A.val i j = ∫ y, L.indicator (fun t => (H t).val i j) y * φ.normed volume (x - y) := by
  have hs (z) (hz : z ∈ ball x (r / 2)) (y) (hy : φ.normed volume (z - y) ≠ 0) : y ∈ L := by
    have hmem : z - y ∈ Function.support (φ.normed volume) := hy
    rw [φ.support_normed_eq, mem_ball, dist_zero_right, ← dist_eq_norm, dist_comm] at hmem
    apply hKL
    refine mem_cthickening_of_dist_le y x r K hx ?_
    exact (dist_triangle y z x).trans ((add_lt_add (hmem.trans hφ) (mem_ball.mp hz)).le.trans_eq
      (add_halves r))
  obtain ⟨d, hd⟩ := hv.2.2.2.2
  have hd₁ :
      (fun z => fderiv ℝ (fun a => ∫ y, L.indicator v y * φ.normed volume (a - y)) z
        (EuclideanSpace.single i 1)) =ᶠ[𝓝 x]
      (fun z => ∫ y, L.indicator (d i) y * φ.normed volume (z - y)) := by
    filter_upwards [ball_mem_nhds x (half_pos hr)] with z hz
    exact fderiv_convolution_of_weak_partial (hd i).2.1 hL hLU φ.contDiff_normed
      φ.hasCompactSupport_normed (hs z hz)
  rw [← fderiv_single_fderiv_single_eq hA i j, hd₁.fderiv_eq]
  exact fderiv_convolution_of_weak_partial ((hd i).2.2 j).2 hL hLU φ.contDiff_normed
    φ.hasCompactSupport_normed (hs x (mem_ball_self (half_pos hr)))

end EndpointFN.Foundation

end
