module

public import EndpointFN.Foundation.PerronBasic
public import EndpointFN.Foundation.Pucci
import EndpointFN.Foundation.PerronTest
import EndpointFN.Foundation.PerronTranslation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith

/-! # Pucci subsolutions under similarities

The test is transported by the inverse similarity.
Here the upper contact is unrestricted and local.
It suffices that the forward similarity maps the testing domain into the original
open set. Its image may be strictly smaller than that set.
-/

public section

open Set Filter
open scoped Topology

namespace EndpointFN.Foundation

variable {n : ℕ}

/-- Dilation scales the two arguments of the second derivative, hence the squared factor. -/
theorem has_hessian_comp_smul {v : Point n → ℝ} {H : Sym n} {x : Point n} (s : ℝ)
    (hH : has_hessian v (s • x) H) :
    has_hessian (fun y => v (s • y)) x ((s ^ 2) • H) := by
  have hs : DifferentiableAt ℝ (fun y : Point n => s • y) x := differentiableAt_id.const_smul s
  have hD : DifferentiableAt ℝ (fun y => fderiv ℝ v (s • y)) x :=
    hH.2.1.comp (f := fun y => s • y) x hs
  have he : fderiv ℝ (fun y => v (s • y)) = fun y => s • fderiv ℝ v (s • y) :=
    funext fun _ => fderiv_comp_smul s
  refine ⟨?_, ?_, fun i j => ?_⟩
  · filter_upwards [hs.continuousAt.tendsto.eventually hH.1] with y hy
    exact hy.comp (f := fun z => s • z) y (differentiableAt_id.const_smul s)
  · rw [he]
    exact hD.const_smul s
  · change (s ^ 2) • H.val i j = _
    rw [he, fderiv_fun_const_smul hD, fderiv_comp_smul, smul_smul, ← pow_two,
      smul_apply, smul_apply, hH.2.2]

/-- Positive changes of scale in the variables and values preserve upper viscosity tests.
The vertical shift cancels when the contact inequality is subtracted. -/
theorem ordinary_subsolution_pucci_similarity (l L : ℝ) (u : Point n → ℝ) (U V : Set (Point n))
    (z : Point n) (s A b : ℝ) (hu : ordinary_subsolution (pucci L l) U u)
    (hV : IsOpen V) (hs : 0 < s) (hA : 0 < A) (hmap : MapsTo (fun y => z + s • y) V U) :
    ordinary_subsolution (pucci L l) V (fun y => A * u (z + s • y) + b) := by
  let T := fun y : Point n => z + s • y
  let S := fun y : Point n => s⁻¹ • (y - z)
  have hT : Continuous T := continuous_const.add (continuous_id.const_smul s)
  have hST (x : Point n) : S (T x) = x := by
    dsimp only [S, T]
    rw [add_sub_cancel_left, inv_smul_smul₀ hs.ne']
  have hTS (x : Point n) : T (S x) = x := by
    dsimp only [S, T]
    rw [smul_inv_smul₀ hs.ne', add_sub_cancel]
  refine ⟨hV, (continuousOn_const.mul (hu.2.1.comp hT.continuousOn hmap)).add continuousOn_const,
    ?_⟩
  intro x hx v hv H hH hm
  have hS : ContDiffAt ℝ 2 S (T x) := (contDiffAt_id.sub contDiffAt_const).const_smul s⁻¹
  have hvc : ContDiffAt ℝ 2 v (S (T x)) := by rwa [hST]
  have hwc : ContDiffAt ℝ 2 (fun y => A⁻¹ * v (S y)) (T x) :=
    contDiffAt_const.mul (hvc.comp (T x) hS)
  have hw : has_hessian (fun y => A⁻¹ * v (S y)) (T x)
      (A⁻¹ • ((s⁻¹ ^ 2) • H)) := by
    have h₀ : has_hessian v (s⁻¹ • s • x) H := by rwa [inv_smul_smul₀ hs.ne']
    have h₁ := has_hessian_translate (has_hessian_comp_smul s⁻¹ h₀) z
    rw [add_comm (s • x) z] at h₁
    exact has_hessian_const_mul h₁ A⁻¹
  have hcontact : IsLocalMax (u - fun y => A⁻¹ * v (S y)) (T x) := by
    have ht : Tendsto S (𝓝 (T x)) (𝓝 x) := by
      simpa only [hST] using hS.continuousAt.tendsto
    have hloc := hm.isLocalMax (hV.mem_nhds hx)
    filter_upwards [ht.eventually hloc] with y hy
    change A * u (T (S y)) + b - v (S y) ≤ A * u (T x) + b - v x at hy
    rw [hTS] at hy
    change u y - A⁻¹ * v (S y) ≤ u (T x) - A⁻¹ * v (S (T x))
    rw [hST, ← mul_le_mul_iff_right₀ hA, mul_sub, mul_sub, mul_inv_cancel_left₀ hA.ne',
      mul_inv_cancel_left₀ hA.ne']
    linarith only [hy]
  have hsign := hu.2.2 (T x) (hmap hx) _ hwc _ hw (hcontact.isLocalMaxOn U)
  rw [pucci_smul _ _ _ (inv_nonneg.mpr hA.le), pucci_smul _ _ _ (sq_nonneg _)] at hsign
  exact (mul_nonneg_iff_of_pos_left (sq_pos_of_pos (inv_pos.mpr hs))).mp
    ((mul_nonneg_iff_of_pos_left (inv_pos.mpr hA)).mp hsign)

/-- Similarity transport in the sign used for nonnegative supersolutions. -/
theorem pucci_subsolution_similarity (l L : ℝ) (u : Point n → ℝ) (U V : Set (Point n))
    (z : Point n) (s A b : ℝ) (hu : ordinary_subsolution (pucci L l) U (-u))
    (hV : IsOpen V) (hs : 0 < s) (hA : 0 < A) (hmap : MapsTo (fun y => z + s • y) V U) :
    ordinary_subsolution (pucci L l) V (-(fun y => A * u (z + s • y) + b)) := by
  have he : -(fun y => A * u (z + s • y) + b) = fun y => A * (-u) (z + s • y) + -b := by
    funext y
    simp only [Pi.neg_apply, mul_neg, neg_add]
  rw [he]
  exact ordinary_subsolution_pucci_similarity l L (-u) U V z s A (-b) hu hV hs hA hmap

end EndpointFN.Foundation

end
