module

public import EndpointFN.Foundation.PerronBasic
import EndpointFN.Foundation.PerronTest
import EndpointFN.Foundation.Hessian
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Recovering the upper test condition from smooth ball comparison -/

public section

open Set Filter Metric
open scoped Topology

namespace EndpointFN.Foundation

variable {n : ℕ} {G : Sym n → ℝ} {U : Set (Point n)} {u v : Point n → ℝ} {x : Point n}

theorem exists_global_smooth_germ (hv : ContDiffAt ℝ 2 v x) :
    ∃ w : Point n → ℝ, ContDiff ℝ 2 w ∧ w =ᶠ[𝓝 x] v := by
  obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.eventually_iff.mp (hv.eventually (by simp))
  let χ : ContDiffBump x := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨fun y => χ y * v y, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ tsupport (χ : Point n → ℝ)
    · rw [χ.tsupport_eq] at hy
      exact χ.contDiffAt.mul (h hy)
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      rw [hz, Pi.zero_apply, zero_mul]
  · filter_upwards [χ.eventuallyEq_one] with y hy
    rw [hy, Pi.one_apply, one_mul]

theorem ordinary_subsolution_of_ball_comparison (hG : Continuous G) (hU : IsOpen U)
    (hu : ContinuousOn u U)
    (hcomp : ∀ (x : Point n) (r : ℝ), 0 < r → closedBall x r ⊆ U →
      ∀ (w : Point n → ℝ) (W : Point n → Sym n), ContDiff ℝ 2 w →
        (∀ z, has_hessian w z (W z)) → (∀ z ∈ ball x r, G (W z) ≤ 0) →
        ∀ b : ℝ, (∀ y ∈ sphere x r, u y - w y ≤ b) → u x - w x ≤ b) :
    ordinary_subsolution G U u := by
  refine ⟨hU, hu, ?_⟩
  intro x hx v hv H hH hm
  by_contra! hneg
  have hsign : 0 < (-1 : ℝ) * G H := by simpa
  obtain ⟨c, hc, w, he, hs⟩ := exists_strict_test_perturbation hG hv hH hsign
  obtain ⟨g, hg, hgw⟩ := exists_global_smooth_germ hs.self_of_nhds.1
  obtain ⟨W, _, hW⟩ := exists_continuous_hessian isOpen_univ hg.contDiffOn
  have hgW (y : Point n) := hW y (mem_univ _)
  have hlocal : ∀ᶠ y in 𝓝 x, G (W y) ≤ 0 := by
    filter_upwards [hs, hgw.eventuallyEq_nhds] with y hy heq
    obtain ⟨K, hK, hneg'⟩ := hy.2
    have hKW : W y = K := by
      apply Subtype.ext
      apply Matrix.ext
      intro i j
      rw [(hgW y).2.2, hK.2.2, heq.fderiv.fderiv_eq]
    rw [hKW]
    linarith only [hneg']
  have hm' : ∀ᶠ y in 𝓝 x, u y - v y ≤ u x - v x := hm.isLocalMax (hU.mem_nhds hx)
  obtain ⟨r, hr, hb⟩ := nhds_basis_closedBall.eventually_iff.mp
    ((hU.eventually_mem hx).and (hm'.and (hgw.and hlocal)))
  have hgx : g x = v x := by rw [hgw.eq_of_nhds, he]; simp
  have hle := hcomp x r hr (fun _ hy => (hb hy).1) g W hg hgW
    (fun _ hy => (hb (ball_subset_closedBall hy)).2.2.2)
    (u x - v x - c * r ^ 2) (by
      intro z hz
      obtain ⟨_, hmz, hgz, _⟩ := hb (sphere_subset_closedBall hz)
      rw [hgz, he, mem_sphere.mp hz]
      linarith only [hmz])
  rw [hgx] at hle
  exact (sub_lt_self _ (mul_pos hc (sq_pos_of_pos hr))).not_ge hle

end EndpointFN.Foundation
end
