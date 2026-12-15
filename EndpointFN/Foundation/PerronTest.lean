module

public import EndpointFN.Frozen.HasHessian
import EndpointFN.Foundation.Hessian
import EndpointFN.Foundation.ClassicalContact
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Strict perturbations of upper and lower tests

When the operator has a strict sign at a test Hessian, a sufficiently small
quadratic perturbation preserves this sign in a neighborhood. The original test
and the perturbed one coincide at the center and separate on every small sphere.
-/

public section

open Set Filter
open scoped Topology

namespace EndpointFN.Foundation

variable {n : ℕ} {G : Sym n → ℝ} {v : Point n → ℝ} {x : Point n} {H : Sym n}

/-- A vertical translation leaves the classical Hessian unchanged. -/
theorem has_hessian_add_const (hH : has_hessian v x H) (c : ℝ) :
    has_hessian (fun y => v y + c) x H := by
  have he : fderiv ℝ (fun y => v y + c) = fderiv ℝ v := funext fun _ => fderiv_add_const c
  refine ⟨hH.1.mono (fun _ hy => hy.add_const c), ?_, ?_⟩
  · rw [he]
    exact hH.2.1
  · rw [he]
    exact hH.2.2

/-- Scaling a function by a real constant scales its classical Hessian. -/
theorem has_hessian_const_mul (hH : has_hessian v x H) (c : ℝ) :
    has_hessian (fun y => c * v y) x (c • H) := by
  have he : fderiv ℝ (fun y => c * v y) =ᶠ[𝓝 x] c • fderiv ℝ v :=
    hH.1.mono fun _ hy => fderiv_const_mul hy c
  refine ⟨hH.1.mono (fun _ hy => hy.const_mul c),
    (hH.2.1.const_smul c).congr_of_eventuallyEq he, fun i j => ?_⟩
  change c • H.val i j = _
  rw [he.fderiv_eq, fderiv_const_smul hH.2.1, smul_apply, smul_apply, hH.2.2]

/-- A strict operator inequality persists at every Hessian of a C² germ nearby. -/
theorem eventually_test_sign (hG : Continuous G) (hv : ContDiffAt ℝ 2 v x)
    (hH : has_hessian v x H) {s : ℝ} (hs : 0 < s * G H) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 v y ∧ ∃ K : Sym n, has_hessian v y K ∧ 0 < s * G K := by
  obtain ⟨V, hV, ho, hx⟩ := eventually_nhds_iff.mp (hv.eventually (by simp))
  have hd : ContDiffOn ℝ 2 v V := fun y hy => (hV y hy).contDiffWithinAt
  obtain ⟨A, hA, hK⟩ := exists_continuous_hessian ho hd
  have hc : ContinuousAt (fun y => s * G (A y)) x :=
    (hG.continuousAt.comp (hA.continuousAt (ho.mem_nhds hx))).const_mul s
  have hpos : 0 < s * G (A x) := by rwa [has_hessian_unique (hK x hx) hH]
  filter_upwards [ho.eventually_mem hx, hc.eventually (lt_mem_nhds hpos)] with y hy h
  exact ⟨hV y hy, A y, hK y hy, h⟩

/-- Perturb in the direction opposite the strict sign by a positive multiple
of squared distance. Choosing s = −1 treats upper tests and s = 1 treats lower tests. -/
theorem exists_strict_test_perturbation (hG : Continuous G) (hv : ContDiffAt ℝ 2 v x)
    (hH : has_hessian v x H) {s : ℝ} (hs : 0 < s * G H) :
    ∃ c : ℝ, 0 < c ∧ ∃ w : Point n → ℝ, (∀ y, w y = v y - s * c * dist y x ^ 2) ∧
      ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 w y ∧ ∃ K : Sym n, has_hessian w y K ∧ 0 < s * G K := by
  let q := fun y : Point n => ‖y - x‖ ^ 2
  have hq : ContDiffAt ℝ 2 q x := (contDiffAt_id.sub contDiffAt_const).norm_sq ℝ
  obtain ⟨M, hM⟩ := exists_has_hessian hq
  have hsmul : Continuous (fun t : ℝ => (s * t) • M) := by
    apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
    change Continuous (fun t : ℝ => (s * t) • M.val)
    exact (continuous_const.mul continuous_id).smul continuous_const
  have hc : Continuous (fun t : ℝ => s * G (H - (s * t) • M)) :=
    (hG.comp (continuous_const.sub hsmul)).const_mul s
  have hpos : 0 < s * G (H - (s * 0) • M) := by simpa only [mul_zero, zero_smul, sub_zero]
  obtain ⟨c, hcp, hcG⟩ := ((hc.tendsto 0).eventually (lt_mem_nhds hpos)).exists_gt
  refine ⟨c, hcp, v - (fun y => s * c * q y), ?_, ?_⟩
  · intro y
    rw [Pi.sub_apply, dist_eq_norm]
  · exact eventually_test_sign hG (hv.sub (contDiffAt_const.mul hq))
      (has_hessian_sub hH (has_hessian_const_mul hM (s * c))) hcG

end EndpointFN.Foundation

end
