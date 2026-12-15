module

public import EndpointFN.Frozen.ClassicalSource
public import EndpointFN.Frozen.HomogeneousSolution
public import EndpointFN.Foundation.Pucci
import EndpointFN.Foundation.Hessian
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.DerivativeTest

/-! # Classical Hessians at viscosity contacts

For the sign convention of §2, an upper test has the larger Hessian.
The argument restricts the test to lines and expands in a basis.
Here the differentiability data come directly from `has_hessian` in every dimension.
-/

public section

open Filter Topology

namespace EndpointFN.Foundation

variable {n : ℕ} {U : Set (Point n)} {u v g : Point n → ℝ} {x : Point n} {H K : Sym n}

/-- Subtracting functions with classical Hessians subtracts their Hessians. -/
theorem has_hessian_sub (hH : has_hessian u x H) (hK : has_hessian v x K) :
    has_hessian (u - v) x (H - K) := by
  have hd := hH.1.and hK.1
  have he : fderiv ℝ (u - v) =ᶠ[𝓝 x] fderiv ℝ u - fderiv ℝ v :=
    hd.mono fun _ hy => fderiv_sub hy.1 hy.2
  refine ⟨hd.mono fun _ hy => hy.1.sub hy.2,
    (hH.2.1.sub hK.2.1).congr_of_eventuallyEq he, fun i j => ?_⟩
  change H.val i j - K.val i j = _
  rw [he.fderiv_eq, fderiv_sub hH.2.1 hK.2.1, sub_apply, sub_apply,
    hH.2.2 i j, hK.2.2 i j]

/-- The coordinate Hessian represents the full second derivative on any pair of vectors. -/
theorem snd_fderiv_eq_dotProduct_mulVec (hH : has_hessian u x H) (a b : Point n) :
    fderiv ℝ (fderiv ℝ u) x a b = a.ofLp ⬝ᵥ H.val.mulVec b.ofLp := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let D := fderiv ℝ (fderiv ℝ u) x
  have expand (z : Point n) : (∑ i, z i • e i) = z := e.sum_repr z
  calc
    _ = D (∑ i, a i • e i) (∑ j, b j • e j) := by rw [expand, expand]
    _ = _ := by
      rw [map_sum D, sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul D, smul_apply, smul_eq_mul, map_sum]
      apply congrArg (a i * ·)
      apply Finset.sum_congr rfl
      intro j _
      change D (e i) (b j • e j) = H.val i j * b j
      rw [map_smul, smul_eq_mul, mul_comm, hH.2.2 i j]
      simp only [e, EuclideanSpace.basisFun_apply, D]

/-- Second derivative along the affine line with initial velocity d. -/
theorem snd_fderiv_eq_deriv_deriv_line (hH : has_hessian u x H) (d : Point n) :
    fderiv ℝ (fderiv ℝ u) x d d = deriv (deriv (fun t : ℝ => u (x + t • d))) 0 := by
  let l := fun t : ℝ => x + t • d
  have hl (t : ℝ) : HasDerivAt l d t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const d).const_add x
  have h0 : x = l 0 := by simp only [l, zero_smul, add_zero]
  have ht : Tendsto l (𝓝 0) (𝓝 x) := h0.symm ▸ (hl 0).continuousAt
  have he : deriv (u ∘ l) =ᶠ[𝓝 0] fun t => fderiv ℝ u (l t) d := by
    filter_upwards [ht.eventually hH.1] with t hy
    exact (hy.hasFDerivAt.comp_hasDerivAt t (hl t)).deriv
  have hd := hH.2.1.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hl 0) h0
  have hev := hd.clm_apply (hasDerivAt_const (0 : ℝ) d)
  rw [map_zero, add_zero] at hev
  exact (he.deriv_eq.trans hev.deriv).symm

private theorem deriv_deriv_nonneg_of_min {f : ℝ → ℝ} {t : ℝ} (hm : IsLocalMin f t)
    (hc : ContinuousAt f t) : 0 ≤ deriv (deriv f) t := by
  by_contra! hn
  have hM := isLocalMax_of_deriv_deriv_neg hn hm.deriv_eq_zero hc
  have he : f =ᶠ[𝓝 t] fun _ => f t := (hm.and hM).mono fun _ hy => le_antisymm hy.2 hy.1
  have hz := he.deriv.deriv_eq
  rw [deriv_const', deriv_const] at hz
  exact hn.ne hz

/-- A local minimum has a positive semidefinite classical Hessian. -/
theorem posSemidef_of_isLocalMin (hH : has_hessian u x H) (hm : IsLocalMin u x) :
    H.val.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg H.property fun a => ?_
  let d : Point n := WithLp.toLp 2 a
  rw [star_trivial]
  change 0 ≤ d.ofLp ⬝ᵥ H.val.mulVec d.ofLp
  rw [← snd_fderiv_eq_dotProduct_mulVec hH, snd_fderiv_eq_deriv_deriv_line hH]
  let l := fun t : ℝ => x + t • d
  have h0 : l 0 = x := by simp only [l, zero_smul, add_zero]
  have hl : ContinuousAt l 0 := continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have hmin : IsLocalMin u (l 0) := h0.symm ▸ hm
  have hu : ContinuousAt u (l 0) := h0.symm ▸ hH.1.self_of_nhds.continuousAt
  exact deriv_deriv_nonneg_of_min (hmin.comp_continuous hl) (hu.comp hl)

variable {l L : ℝ} {F : Sym n → ℝ}

/-- At an upper contact ellipticity gives the larger operator value to the test.
At a lower contact the inequality reverses. -/
theorem elliptic_contact (hF : elliptic l L F) (hl : 0 ≤ l)
    (hH : has_hessian u x H) (hK : has_hessian v x K) :
    (IsLocalMax (u - v) x → F H ≤ F K) ∧ (IsLocalMin (u - v) x → F K ≤ F H) := by
  constructor
  · intro hm
    have hmin : IsLocalMin (v - u) x := by
      rw [← neg_sub]
      exact hm.neg
    exact elliptic_mono hF hl H K (posSemidef_of_isLocalMin (has_hessian_sub hK hH) hmin)
  · exact fun hm => elliptic_mono hF hl K H (posSemidef_of_isLocalMin (has_hessian_sub hH hK) hm)

/-- Pointwise contact inequalities for the actual classical source, including nonzero data. -/
theorem classical_source_contact (hF : elliptic l L F) (hl : 0 ≤ l)
    (hu : classical_source F U u g) (hx : x ∈ U) (hK : has_hessian v x K) :
    (IsLocalMaxOn (u - v) U x → g x ≤ F K) ∧ (IsLocalMinOn (u - v) U x → F K ≤ g x) := by
  obtain ⟨H, hH, hg⟩ := hu.2 x hx
  rw [hg]
  have hc := elliptic_contact hF hl hH hK
  exact ⟨fun h => hc.1 (h.isLocalMax (hu.1.mem_nhds hx)),
    fun h => hc.2 (h.isLocalMin (hu.1.mem_nhds hx))⟩

/-- Zero classical source implies the ordinary homogeneous viscosity inequalities. -/
theorem homogeneous_solution_of_classical_source (hF : elliptic l L F) (hl : 0 ≤ l)
    (hu : classical_source F U u 0) : homogeneous_solution F U u := by
  refine ⟨hu.1, ?_, fun _ hx _ _ _ hK => classical_source_contact hF hl hu hx hK⟩
  intro x hx
  obtain ⟨H, hH, _⟩ := hu.2 x hx
  exact hH.1.self_of_nhds.continuousAt.continuousWithinAt

end EndpointFN.Foundation

end
