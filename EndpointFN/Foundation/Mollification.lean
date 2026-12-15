module

public import EndpointFN.Frozen.SobolevTest
public import EndpointFN.Frozen.HasHessian
import EndpointFN.Foundation.Hessian
import EndpointFN.Foundation.MollificationDeriv
import EndpointFN.Foundation.MollificationLp

/-!
# Smooth approximation of local second-order Sobolev tests

On any compact subset K of the test domain, one smooth function approximates
the representative uniformly and its Hessian approximates every entry of the
specified weak Hessian in Lᵖ. Truncation to a larger compact neighborhood
requires no assumptions at the boundary of the original domain.

The normalized bump sequence and uniform estimate follow the argument credited in NOTICE.md.
-/

public section

open MeasureTheory Set Metric Filter
open scoped ContDiff Topology

namespace EndpointFN.Foundation

variable {n : ℕ} {p ε r : ℝ} {U L K : Set (Point n)} {v : Point n → ℝ}
  {H : Point n → Sym n}

private theorem eventually_uniform_convolution_indicator
    (hL : IsCompact L) (hv : ContinuousOn v L) (hr : 0 < r) (hKL : cthickening r K ⊆ L)
    {φ : ℕ → ContDiffBump (0 : Point n)} (hφ : Tendsto (fun k => (φ k).rOut) atTop (𝓝 0))
    (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x ∈ K, |(∫ y, L.indicator v y * (φ k).normed volume (x - y)) - v x| < ε := by
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hL.uniformContinuousOn_of_continuous hv) (ε / 2) (half_pos hε)
  have hi : Integrable (L.indicator v) :=
    (integrable_indicator_iff hL.measurableSet).mpr (hv.integrableOn_compact hL)
  filter_upwards [hφ.eventually (gt_mem_nhds hr), hφ.eventually (gt_mem_nhds hδ)] with k hkr hkδ
  intro x hx
  have hxL := hKL (self_subset_cthickening _ hx)
  have hnear (y) (hy : y ∈ ball x (φ k).rOut) :
      dist (L.indicator v y) (L.indicator v x) ≤ ε / 2 := by
    have hyL := hKL (mem_cthickening_of_dist_le y x r K hx ((mem_ball.mp hy).trans hkr).le)
    rw [indicator_of_mem hxL, indicator_of_mem hyL]
    exact (hu y hyL x hxL ((mem_ball.mp hy).trans hkδ)).le
  have herr := (φ k).dist_normed_convolution_le hi.aestronglyMeasurable hnear
  rw [convolution_lsmul_swap, indicator_of_mem hxL, Real.dist_eq] at herr
  simpa only [smul_eq_mul, mul_comm] using herr.trans_lt (half_lt_self hε)

private theorem eventually_hessian_convolution_error (hp : 1 ≤ p)
    (hv : sobolev_test p U v H) (hL : IsCompact L) (hLU : L ⊆ U)
    {φ : ℕ → ContDiffBump (0 : Point n)} (hφ : Tendsto (fun k => (φ k).rOut) atTop (𝓝 0))
    (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ i j : Fin n,
      eLpNorm (fun x => (∫ y, L.indicator (fun t => (H t).val i j) y *
        (φ k).normed volume (x - y)) - L.indicator (fun t => (H t).val i j) x)
        (ENNReal.ofReal p) volume < ENNReal.ofReal ε := by
  obtain ⟨_, hd⟩ := hv.2.2.2.2
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  have hij := ((hd i).2.2 j).1.2.2 L hL hLU
  have hi := (memLp_indicator_iff_restrict hL.measurableSet.nullMeasurableSet).mpr hij
  have ht := tendsto_eLpNorm_normed_convolution_sub_of_one_le hφ hp hi
  simpa only [smul_eq_mul, mul_comm] using ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))

/-- A single globally smooth approximation on any compact interior set gives
uniform accuracy for the function and Lᵖ accuracy for each Hessian entry. -/
theorem exists_smooth_approximation_of_sobolev_test (hp : 1 ≤ p)
    (hv : sobolev_test p U v H) (hK : IsCompact K) (hKU : K ⊆ U) (hε : 0 < ε) :
    ∃ w : Point n → ℝ, ∃ W : Point n → Sym n, ContDiff ℝ ∞ w ∧ Continuous W ∧
      (∀ x, has_hessian w x (W x)) ∧ (∀ x ∈ K, |w x - v x| < ε) ∧
      ∀ i j, eLpNorm (fun x => (W x).val i j - (H x).val i j)
        (ENNReal.ofReal p) (volume.restrict K) < ENNReal.ofReal ε := by
  obtain ⟨r, hr, hLU⟩ := hK.exists_cthickening_subset_open hv.2.1 hKU
  let L := cthickening r K
  have hL : IsCompact L := hK.cthickening
  have hvL : ContinuousOn v L := hv.2.2.1.mono hLU
  let φ : ℕ → ContDiffBump (0 : Point n) := fun k =>
    { rIn := (1 / ((k : ℝ) + 1)) / 2
      rOut := 1 / ((k : ℝ) + 1)
      rIn_pos := by positivity
      rIn_lt_rOut := half_lt_self (by positivity) }
  have hφ : Tendsto (fun k => (φ k).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hu := eventually_uniform_convolution_indicator hL hvL hr (K := K) Subset.rfl hφ hε
  have hh := eventually_hessian_convolution_error hp hv hL hLU hφ hε
  obtain ⟨k, hk, hval, hess⟩ :=
    ((hφ.eventually (gt_mem_nhds (half_pos hr))).and (hu.and hh)).exists
  let w := fun x => ∫ y, L.indicator v y * (φ k).normed volume (x - y)
  have hw : ContDiff ℝ ∞ w := contDiff_convolution_indicator hvL hL
    (φ k).contDiff_normed (φ k).hasCompactSupport_normed
  have hw₂ : ContDiff ℝ 2 w := hw.of_le (by simp)
  obtain ⟨W, hW, hWH⟩ := exists_continuous_hessian isOpen_univ hw₂.contDiffOn
  refine ⟨w, W, hw, continuousOn_univ.mp hW, fun x => hWH x (mem_univ x), hval, ?_⟩
  intro i j
  let G := L.indicator (fun t => (H t).val i j)
  have heq : (fun x => (W x).val i j - (H x).val i j) =ᵐ[volume.restrict K]
      (fun x => (∫ y, G y * (φ k).normed volume (x - y)) - G x) := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    dsimp only [G]
    rw [hessian_convolution_indicator hv hr hL hLU hx Subset.rfl (φ k) hk
      (hWH x (mem_univ x)) i j, indicator_of_mem (self_subset_cthickening K hx)]
  rw [eLpNorm_congr_ae heq]
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt (hess i j)

end EndpointFN.Foundation

end
