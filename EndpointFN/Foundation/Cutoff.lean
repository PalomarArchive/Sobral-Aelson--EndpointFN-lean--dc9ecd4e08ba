module

public import EndpointFN.Frozen.SobolevTest
import EndpointFN.Foundation.CutoffProduct
import EndpointFN.Foundation.Hessian
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Localizing a Sobolev contact

For zero-datum equivalence, apply the weak cutoff product rule twice. The mixed terms interchange
under transposition, so the new Hessian is represented by a symmetric matrix
at every point. On the open region where the cutoff is one the representative
is exactly the original Hessian.
-/

public section

open Set Filter Metric
open scoped ContDiff Topology

namespace EndpointFN.Foundation

variable {n : ℕ} {p : ℝ} {U V : Set (Point n)} {v χ : Point n → ℝ}
  {H : Point n → Sym n} {x : Point n}

/-- The zero extension of a cutoff Sobolev test has a symmetric weak Hessian
which agrees pointwise with the given field wherever the cutoff is locally one. -/
theorem sobolev_test_mul_cutoff (hv : sobolev_test p V v H) (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ V) (hU : IsOpen U) (hVU : V ⊆ U) :
    ∃ K : Point n → Sym n, sobolev_test p U (fun x => v x * χ x) K ∧
      ∀ x, χ =ᶠ[𝓝 x] 1 → K x = H x := by
  obtain ⟨hp, hV, hv, hlp, d, hd⟩ := hv
  let e : Fin n → Point n := fun i => EuclideanSpace.single i 1
  let D := fun i x => fderiv ℝ χ x (e i)
  have hD (i) : ContDiff ℝ ∞ (D i) :=
    (hχ.fderiv_right (by simp)).clm_apply contDiff_const
  have hcD (i) : HasCompactSupport (D i) := hc.fderiv_apply ℝ (e i)
  have hsD (i) : tsupport (D i) ⊆ V := (tsupport_fderiv_apply_subset ℝ (e i)).trans hs
  let M := fun x => Matrix.of fun i j =>
    ((H x).val i j * χ x + d i x * D j x) +
      (d j x * D i x + v x * fderiv ℝ (D i) x (e j))
  have hM (x) : IsSelfAdjoint (M x) := by
    have hχ₂ : ContDiff ℝ 2 χ := hχ.of_le (by simp)
    obtain ⟨A, hA⟩ := exists_has_hessian (hχ₂.contDiffAt (x := x))
    have hsym := (Matrix.isHermitian_iff_isSelfAdjoint.mpr (H x).property).isSymm
    have hAsym := (Matrix.isHermitian_iff_isSelfAdjoint.mpr A.property).isSymm
    apply Matrix.isHermitian_iff_isSelfAdjoint.mp
    apply Matrix.isHermitian_iff_isSymm.mpr
    apply Matrix.IsSymm.ext
    intro i j
    have hentry (i j) : fderiv ℝ (D i) x (e j) = A.val i j :=
      fderiv_single_fderiv_single_eq hA i j
    dsimp only [M, Matrix.of_apply]
    rw [hsym.apply i j, hentry i j, hentry j i, hAsym.apply i j]
    ac_rfl
  let K : Point n → Sym n := fun x => ⟨M x, hM x⟩
  refine ⟨K, ?_, ?_⟩
  · refine ⟨hp, hU, (continuous_mul_cutoff hV hv hχ.continuous hs).continuousOn,
      local_lp_mul_cutoff hlp hχ.continuous hc hs hU,
      fun i x => d i x * χ x + v x * D i x, ?_⟩
    intro i
    obtain ⟨hi, hwi, hij⟩ := hd i
    refine ⟨local_lp_add (local_lp_mul_cutoff hi hχ.continuous hc hs hU)
        (local_lp_mul_cutoff hlp (hD i).continuous (hcD i) (hsD i) hU),
      weak_partial_mul_cutoff hwi hχ hc hs hU hVU, ?_⟩
    intro j
    obtain ⟨hijLp, hwij⟩ := hij j
    have hDD : Continuous (fun x => fderiv ℝ (D i) x (e j)) :=
      ((hD i).continuous_fderiv (by simp)).clm_apply continuous_const
    have hcDD := (hcD i).fderiv_apply ℝ (e j)
    have hsDD := (tsupport_fderiv_apply_subset ℝ (e j)).trans (hsD i)
    exact ⟨local_lp_add
        (local_lp_add (local_lp_mul_cutoff hijLp hχ.continuous hc hs hU)
          (local_lp_mul_cutoff hi (hD j).continuous (hcD j) (hsD j) hU))
        (local_lp_add (local_lp_mul_cutoff (hd j).1 (hD i).continuous (hcD i) (hsD i) hU)
          (local_lp_mul_cutoff hlp hDD hcDD hsDD hU)),
      weak_partial_add (weak_partial_mul_cutoff hwij hχ hc hs hU hVU)
        (weak_partial_mul_cutoff (hd j).2.1 (hD i) (hcD i) (hsD i) hU hVU)⟩
  · intro x hone
    have hzero (i) : D i =ᶠ[𝓝 x] 0 := by
      filter_upwards [hone.fderiv (𝕜 := ℝ)] with y hy
      change fderiv ℝ χ y (e i) = 0
      rw [hy, fderiv_one, Pi.zero_apply, zero_apply]
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    dsimp only [K, M, Matrix.of_apply]
    rw [hone.eq_of_nhds, Pi.one_apply, (hzero i).eq_of_nhds, (hzero j).eq_of_nhds,
      (hzero i).fderiv_eq (𝕜 := ℝ), fderiv_zero]
    simp only [Pi.zero_apply, zero_apply, mul_one, mul_zero, add_zero]

/-- An ambient Sobolev test agrees with a given local test and its specified Hessian
on an open neighborhood of the contact. No regularity at the boundary of V is needed. -/
theorem exists_sobolev_test_extension (hv : sobolev_test p V v H) (hU : IsOpen U)
    (hVU : V ⊆ U) (hx : x ∈ V) :
    ∃ W : Set (Point n), IsOpen W ∧ x ∈ W ∧ W ⊆ V ∧
      ∃ v' H', sobolev_test p U v' H' ∧ EqOn v' v W ∧ EqOn H' H W := by
  obtain ⟨r, hr, hrV⟩ := nhds_basis_closedBall.mem_iff.mp (hv.2.1.mem_nhds hx)
  let χ : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hs : tsupport χ ⊆ V := χ.tsupport_eq ▸ hrV
  have hWV : ball x χ.rIn ⊆ V :=
    (ball_subset_ball χ.rIn_lt_rOut.le).trans (ball_subset_closedBall.trans hrV)
  obtain ⟨K, hK, hKH⟩ :=
    sobolev_test_mul_cutoff hv χ.contDiff χ.hasCompactSupport hs hU hVU
  refine ⟨ball x χ.rIn, isOpen_ball, mem_ball_self χ.rIn_pos, hWV,
    fun y => v y * χ y, K, hK, ?_, ?_⟩
  · intro y hy
    change v y * χ y = v y
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hy), mul_one]
  · exact fun y hy => hKH y (χ.eventuallyEq_one_of_mem_ball hy)

end EndpointFN.Foundation

end
