module

public import EndpointFN.Frozen.HasHessian
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # The trace of the Hessian is Lipschitz on the unit sphere -/

public section
open EndpointFN Metric Set Filter
open scoped Topology NNReal ContDiff
namespace EndpointFN.Cartan

theorem trace_lipschitz {n : ℕ} {u : Point n → ℝ} {H : Point n → Sym n}
    (hu : ∀ x ≠ 0, ContDiffAt ℝ ∞ u x) (hH : ∀ x ≠ 0, has_hessian u x (H x)) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun x => (H x).val.trace) (sphere 0 1) := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_sphere _ _)
  intro x hx
  have hx0 : x ≠ 0 := norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hx]; norm_num)
  have hd := (hu x hx0).fderiv_right (m := 2) (by norm_num)
  have hd₂ := hd.fderiv_right (m := 1) (by norm_num)
  let e : Fin n → Point n := fun i => EuclideanSpace.single i 1
  have htr : ContDiffAt ℝ 1 (fun y => (H y).val.trace) x := by
    have hs : ContDiffAt ℝ 1 (fun y => ∑ i, fderiv ℝ (fderiv ℝ u) y (e i) (e i)) x :=
      ContDiffAt.sum fun i _ =>
        (hd₂.clm_apply (contDiffAt_const (c := e i))).clm_apply contDiffAt_const
    apply hs.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hx0] with y hy
    exact Finset.sum_congr rfl fun i _ => (hH _ hy).2.2 i i
  obtain ⟨K,V,hV,hK⟩ := htr.exists_lipschitzOnWith
  exact ⟨K,V,mem_nhdsWithin_of_mem_nhds hV,hK⟩

end EndpointFN.Cartan
end
