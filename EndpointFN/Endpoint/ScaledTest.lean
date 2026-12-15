module

public import EndpointFN.Endpoint.TestSimilarity
public import EndpointFN.Frozen.SobolevTest
import EndpointFN.Foundation.BoundaryBarriers
import EndpointFN.Foundation.Maximum
import EndpointFN.Foundation.SmoothTest
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Transport of the weak Hessian under a similarity

Test the original weak partial derivative against the compactly supported
function composed with the forward similarity. One factor of the inverse
radius occurs for each weak derivative. The affine correction has Hessian zero.
-/

public section

open MeasureTheory Set
open scoped RealInnerProductSpace ContDiff

namespace EndpointFN.Endpoint

variable {n : ℕ} {r p : ℝ} {V : Set (Point n)} {v w : Point n → ℝ}
  {i : Fin n} {H : Point n → Sym n}

private theorem testSimilarity_fderiv (x : Point n) (hr : 0 < r) (ψ : Point n → ℝ)
    (y e : Point n) :
    let T := testSimilarity x hr
    fderiv ℝ (ψ ∘ T) y e = r * fderiv ℝ ψ (T y) e := by
  intro T
  change fderiv ℝ (fun t => ψ (x + r • t)) y e = _
  rw [fderiv_comp_smul (f := fun z => ψ (x+z)) r, fderiv_comp_add_left]
  rfl

/-- Transport one distributional derivative, allowing a constant multiplier
to carry the first derivative factor through the second differentiation. -/
theorem weak_partial_scale (x : Point n) (hr : 0 < r) (c : ℝ)
    (hv : weak_partial V v w i) :
    let S := (testSimilarity x hr).symm
    weak_partial (S ⁻¹' V) (fun z => c * v (S z)) (fun z => (c*r⁻¹) * w (S z)) i := by
  intro S
  let T := testSimilarity x hr
  refine ⟨hv.1.preimage S.continuous, testSimilarity_locallyIntegrableOn x hr c hv.1 hv.2.1,
    testSimilarity_locallyIntegrableOn x hr (c*r⁻¹) hv.1 hv.2.2.1, ?_⟩
  intro ψ hψ hc hs
  have hT : ContDiff ℝ ∞ T := contDiff_const.add (contDiff_id.const_smul r)
  have hsub : tsupport (ψ ∘ T) ⊆ V := by
    rw [tsupport_comp_eq_preimage]
    intro y hy
    have h : S (T y) ∈ V := hs hy
    exact T.symm_apply_apply y ▸ h
  have h := hv.2.2.2 (ψ ∘ T) (hψ.comp hT) (hc.comp_homeomorph T) hsub
  have hchange (f : Point n → ℝ) :
      (∫ z in S ⁻¹' V, f z) = r^n * ∫ y in V, f (T y) := by
    simpa only [S, T, Homeomorph.apply_symm_apply] using
      testSimilarity_integral x hr V (fun y => f (T y))
  let e : Point n := EuclideanSpace.single i 1
  have hleft : (fun y => c * v (S (T y)) * fderiv ℝ ψ (T y) e) =
      fun y => (c*r⁻¹) * (v y * fderiv ℝ (ψ ∘ T) y e) := by
    funext y
    have he : fderiv ℝ (ψ ∘ T) y e = r * fderiv ℝ ψ (T y) e :=
      testSimilarity_fderiv x hr ψ y e
    rw [show S (T y) = y from T.symm_apply_apply y, he]
    field_simp
  have hright : (fun y => c*r⁻¹ * w (S (T y)) * ψ (T y)) =
      fun y => (c*r⁻¹) * (w y * (ψ ∘ T) y) := by
    funext y
    rw [show S (T y) = y from T.symm_apply_apply y, mul_assoc]
    rfl
  rw [hchange, hchange, hleft, hright, integral_const_mul, integral_const_mul, h]
  ring

/-- The symmetric weak Hessian is multiplied by the inverse squared radius. -/
theorem sobolev_test_scale (x : Point n) (hr : 0 < r) (hv : sobolev_test p V v H) :
    let S := (testSimilarity x hr).symm
    sobolev_test p (S ⁻¹' V) (fun z => v (S z)) (fun z => (r^2)⁻¹ • H (S z)) := by
  intro S
  obtain ⟨hp, hV, hc, hl, d, hd⟩ := hv
  refine ⟨hp, hV.preimage S.continuous, hc.comp S.continuous.continuousOn (fun _ h => h),
    ?_, fun i z => r⁻¹ * d i (S z), ?_⟩
  · simpa only [one_mul] using testSimilarity_local_lp x hr 1 hl
  intro i
  obtain ⟨hi, hiw, hij⟩ := hd i
  refine ⟨testSimilarity_local_lp x hr r⁻¹ hi, ?_, ?_⟩
  · simpa only [one_mul] using weak_partial_scale x hr 1 hiw
  intro j
  change local_lp p (S ⁻¹' V) (fun z => (r^2)⁻¹ * (H (S z)).val i j) ∧
    weak_partial (S ⁻¹' V) (fun z => r⁻¹ * d i (S z))
      (fun z => (r^2)⁻¹ * (H (S z)).val i j) j
  refine ⟨testSimilarity_local_lp x hr (r^2)⁻¹ (hij j).1, ?_⟩
  simpa only [← pow_two, inv_pow] using weak_partial_scale x hr r⁻¹ (hij j).2

/-- Restore the affine function subtracted in the normalized solution. -/
theorem sobolev_test_scale_add_affine (x : Point n) (hr : 0 < r)
    (hv : sobolev_test p V v H) (a : ℝ) (b : Point n) :
    let S := (testSimilarity x hr).symm
    sobolev_test p (S ⁻¹' V) (fun z => v (S z) + (a + ⟪b,z⟫))
      (fun z => (r^2)⁻¹ • H (S z)) := by
  intro S
  let A := InnerProductSpace.toDual ℝ (Point n) b
  have hs := sobolev_test_scale x hr hv
  have ha : sobolev_test p (S ⁻¹' V) (fun z => a + A z) (fun _ => 0) :=
    Foundation.sobolev_test_of_contDiffOn hv.1 (hv.2.1.preimage S.continuous)
      (contDiff_const.add A.contDiff).contDiffOn (fun z _ => Foundation.has_hessian_affine A a z)
  simpa only [A, InnerProductSpace.toDual_apply_apply, add_zero] using
    Foundation.sobolev_test_add hs ha

end EndpointFN.Endpoint

end
