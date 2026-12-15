module

public import EndpointFN.Frozen.Elliptic
public import Examples.RadialTerm
import EndpointFN.Cartan.FixedDimension
import EndpointFN.Cartan.Separation
import EndpointFN.Cartan.TraceLipschitz
import EndpointFN.Cartan.Operator
import EndpointFN.Foundation.Hessian
import EndpointFN.Foundation.PucciSimilarity
import EndpointFN.Foundation.PerronTest
import EndpointFN.Foundation.RhsComparison
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A homogeneous elliptic solution whose even part is strictly convex off zero

Add a positive radial perturbation to the odd Cartan profile. The separation
bound on the Hessian cone persists, so one elliptic operator annihilates the
perturbed Hessian at every nonzero point.
-/

public section
open EndpointFN EndpointFN.Cartan EndpointFN.Foundation Set
open scoped ContDiff RealInnerProductSpace
namespace SignedExample

variable {n : ℕ}

private theorem scaled_hessian {h : Point n → ℝ} {H : Point n → Sym n}
    (hH : ∀ x ≠ 0, has_hessian h x (H x))
    (hs : ∀ (t : ℝ) (x : Point n), 0 < t → h (t • x) = t ^ (1 + 1/2 : ℝ) * h x)
    (t : ℝ) (x : Point n) (ht : 0 < t) (hx : x ≠ 0) :
    H (t • x) = t ^ ((1/2 : ℝ) - 1) • H x := by
  have e : (fun y => h (t • y)) = fun y => t ^ (1 + 1/2 : ℝ) * h y :=
    funext fun y => hs t y ht
  have h₁ := has_hessian_comp_smul t (hH _ (smul_ne_zero ht.ne' hx))
  rw [e] at h₁
  have he := has_hessian_unique h₁ (has_hessian_const_mul (hH x hx) _)
  apply (smul_right_injective _ (pow_ne_zero 2 ht.ne'))
  dsimp only
  rw [he, smul_smul, ← Real.rpow_natCast, ← Real.rpow_add ht,
    show ((2 : ℕ) : ℝ) + (1/2 - 1) = 1 + 1/2 by norm_num]

private theorem total_hessian {v : Point n → ℝ} (hv : ∀ x ≠ 0, ContDiffAt ℝ ∞ v x) :
    ∃ A : Point n → Sym n, ∀ x ≠ 0, has_hessian v x (A x) := by
  have hU : IsOpen ({0}ᶜ : Set (Point n)) := isClosed_singleton.isOpen_compl
  have hc : ContDiffOn ℝ 2 v ({0}ᶜ : Set (Point n)) :=
    fun x hx => ((hv x hx).of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)).contDiffWithinAt
  obtain ⟨A, _, ha⟩ := exists_continuous_hessian hU hc
  exact ⟨A,fun x hx => ha x hx⟩

private theorem perturbed_separation
    {A R : Point n → Sym n}
    (hR : ∀ x ≠ 0, has_hessian (fun y : Point n => ‖y‖ ^ (3/2 : ℝ)) x (R x))
    {u v : Point n} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∃ z : Point n, ‖z‖ = 1 ∧
      (1/16 : ℝ) * ‖a • u - b • v‖ ≤ z.ofLp ⬝ᵥ (a • A u - b • A v).val.mulVec z.ofLp) :
    let H := fun x => A x + (1/128 : ℝ) • R x
    ∃ z : Point n, ‖z‖ = 1 ∧
      (5/128 : ℝ) * ‖a • u - b • v‖ ≤ z.ofLp ⬝ᵥ (a • H u - b • H v).val.mulVec z.ofLp := by
  obtain ⟨z,hz,h⟩ := hA
  have hu₀ : u ≠ 0 := norm_pos_iff.mp (by rw [hu]; norm_num)
  have hv₀ : v ≠ 0 := norm_pos_iff.mp (by rw [hv]; norm_num)
  have h₁ := radial_form hu hz (hR _ hu₀)
  have h₂ := radial_form hv hz (hR _ hv₀)
  have h₃ := radial_separation hu hv hz a b ha hb
  refine ⟨z,hz,?_⟩
  change (1/16 : ℝ) * ‖a • u - b • v‖ ≤
    z.ofLp ⬝ᵥ (a • (A u).val - b • (A v).val).mulVec z.ofLp at h
  change (5/128 : ℝ) * ‖a • u - b • v‖ ≤ z.ofLp ⬝ᵥ
    (a • ((A u).val + (1/128 : ℝ) • (R u).val) -
     b • ((A v).val + (1/128 : ℝ) • (R v).val)).mulVec z.ofLp
  simp only [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.add_mulVec,
    dotProduct_sub,dotProduct_smul,dotProduct_add,smul_eq_mul,h₁,h₂] at h ⊢
  linarith only [h,h₃]

/-- The odd part is Cartan's cubic divided by the three-halves power of the radius.
The explicitly prescribed even part prevents cancellation after a sign change. -/
theorem perturbed_solution :
    ∃ L : ℝ, 1 ≤ L ∧ ∃ F : Sym 8 → ℝ, elliptic 1 L F ∧
      (∀ (t : ℝ) (X : Sym 8), 0 < t → F (t • X) = t * F X) ∧
      ∃ h : Point 8 → ℝ, ∃ H : Point 8 → Sym 8,
        (∀ x ≠ 0, ContDiffAt ℝ ∞ h x) ∧ (∀ x ≠ 0, has_hessian h x (H x)) ∧
        (∀ x ≠ 0, F (H x) = 0) ∧
        (∀ (t : ℝ) (x : Point 8), 0 < t → h (t • x) = t ^ (1 + 1/2 : ℝ) * h x) ∧
        (∀ x : Point 8, h (-x) + h x = (1/64 : ℝ) * ‖x‖ ^ (3/2 : ℝ)) ∧
        (∀ (t : ℝ) (x : Point 8), 0 < t → x ≠ 0 →
          H (t • x) = t ^ ((1/2 : ℝ) - 1) • H x) := by
  obtain ⟨E,hE,hip,hsurj⟩ := parametrization_eight
  let q : Point 8 → ℝ := fun x => ‖x‖ ^ (3/2 : ℝ)
  let h : Point 8 → ℝ := fun x => candidate E x + (1/128 : ℝ) * q x
  have hq : ∀ x ≠ 0, ContDiffAt ℝ ∞ q x := fun _ hx =>
    (contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)
  have hc : ∀ x ≠ 0, ContDiffAt ℝ ∞ h x := fun x hx =>
    (candidate_smooth E hx).add (contDiffAt_const.mul (hq x hx))
  have hs : ∀ (t : ℝ) (x : Point 8), 0 < t → h (t • x) = t ^ (1 + 1/2 : ℝ) * h x := by
    intro t x ht
    unfold h q
    rw [candidate_smul E ht, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
      Real.mul_rpow ht.le (norm_nonneg _), show (1 + 1/2 : ℝ) = 3/2 by norm_num]
    ring
  obtain ⟨A,hA⟩ := total_hessian (v := candidate E) (fun _ hx => candidate_smooth E hx)
  obtain ⟨R,hR⟩ := total_hessian hq
  let H := fun x => A x + (1/128 : ℝ) • R x
  have hH : ∀ x ≠ 0, has_hessian h x (H x) := fun x hx =>
    has_hessian_add (hA x hx) (has_hessian_const_mul (hR x hx) _)
  have hscale := scaled_hessian hH hs
  obtain ⟨L,hL,F,hF,hpos,hzero⟩ := exists_elliptic_for_hessian (α := 1/2)
    (by norm_num) (trace_lipschitz hc hH)
    ⟨5/128,by norm_num,fun u v hu hv a b ha hb =>
      perturbed_separation hR hu hv a b ha hb
        (candidate_separation E hE hip hsurj hA u v hu hv a b ha hb)⟩ hscale
  refine ⟨L,hL,F,hF,hpos,h,H,hc,hH,hzero,hs,?_,hscale⟩
  intro x
  have ho : cubic E (-x) = -cubic E x := by
    have he := cubic_smul E (-1) x
    norm_num at he
    exact he
  unfold h q candidate
  rw [ho,norm_neg]
  ring

end SignedExample
end
