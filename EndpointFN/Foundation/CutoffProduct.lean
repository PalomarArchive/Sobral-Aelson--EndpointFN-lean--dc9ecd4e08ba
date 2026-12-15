module

public import EndpointFN.Frozen.LocalLp
public import EndpointFN.Frozen.WeakPartial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Weak product rule for compactly supported cutoffs

For localization, multiply a function on V by a smooth cutoff supported
strictly in V. The literal product on the ambient space already extends by zero.
The arguments for compact supports, linearity and integration against the product
test are applied to individual coordinate derivatives.
-/

public section

open MeasureTheory Set
open scoped ContDiff

namespace EndpointFN.Foundation

variable {n : ℕ} {p : ℝ} {U V : Set (Point n)} {v w f g χ : Point n → ℝ} {i : Fin n}

/-- The local Lᵖ condition is additive, including at exponents below one. -/
theorem local_lp_add (hv : local_lp p V v) (hf : local_lp p V f) :
    local_lp p V (fun x => v x + f x) :=
  ⟨hv.1, hv.2.1, fun K hc hs => (hv.2.2 K hc hs).add (hf.2.2 K hc hs)⟩

/-- Multiplying by a compact cutoff gives a globally integrable p-th power. -/
theorem memLp_mul_cutoff (hv : local_lp p V v) (hχ : Continuous χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ V) :
    MemLp (fun x => v x * χ x) (ENNReal.ofReal p) volume := by
  have hi := (memLp_indicator_iff_restrict hc.measurableSet.nullMeasurableSet).mpr
    (hv.2.2 _ hc hs)
  have he : (fun x => v x * χ x) = (tsupport χ).indicator v * χ := by
    funext x
    rw [Pi.mul_apply]
    by_cases hx : x ∈ tsupport χ
    · rw [indicator_of_mem hx]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero]
  rw [he]
  exact hi.mul (hχ.memLp_top_of_hasCompactSupport hc volume)

/-- The cutoff product belongs locally to Lᵖ on any open ambient domain. -/
theorem local_lp_mul_cutoff (hv : local_lp p V v) (hχ : Continuous χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ V) (hU : IsOpen U) :
    local_lp p U (fun x => v x * χ x) :=
  ⟨hv.1, hU, fun K _ _ => (memLp_mul_cutoff hv hχ hc hs).restrict K⟩

/-- Integrability on the support suffices for integrability of the extended product. -/
theorem integrable_mul_cutoff (hv : LocallyIntegrableOn v V volume) (hχ : Continuous χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ V) :
    Integrable (fun x => v x * χ x) := by
  have hi := (hv.integrableOn_compact_subset hs hc).mul_continuousOn hχ.continuousOn hc
  apply hi.integrable_of_forall_notMem_eq_zero
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

/-- The product is continuous even across the boundary of V. -/
theorem continuous_mul_cutoff (hV : IsOpen V) (hv : ContinuousOn v V) (hχ : Continuous χ)
    (hs : tsupport χ ⊆ V) : Continuous (fun x => v x * χ x) :=
  continuous_of_tsupport fun _ hx =>
    (hv.continuousAt (hV.mem_nhds (hs (tsupport_mul_subset_right hx)))).mul hχ.continuousAt

/-- Linearity of a weak partial derivative for the actual representatives. -/
theorem weak_partial_add (hv : weak_partial V v w i) (hf : weak_partial V f g i) :
    weak_partial V (fun x => v x + f x) (fun x => w x + g x) i := by
  obtain ⟨hV, hv, hw, hvw⟩ := hv
  obtain ⟨_, hf, hg, hfg⟩ := hf
  refine ⟨hV, hv.add hf, hw.add hg, ?_⟩
  intro ψ hψ hc hs
  let e : Point n := EuclideanSpace.single i 1
  have hd : Continuous (fun x => fderiv ℝ ψ x e) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdc := hc.fderiv_apply ℝ e
  have hds := (tsupport_fderiv_apply_subset ℝ e).trans hs
  simp only [add_mul]
  rw [integral_add (integrable_mul_cutoff hv hd hdc hds).integrableOn
      (integrable_mul_cutoff hf hd hdc hds).integrableOn,
    integral_add (integrable_mul_cutoff hw hψ.continuous hc hs).integrableOn
      (integrable_mul_cutoff hg hψ.continuous hc hs).integrableOn,
    hvw ψ hψ hc hs, hfg ψ hψ hc hs, neg_add]

/-- Multiplication by a smooth cutoff supported in V gives the Leibniz rule on U.
The original weak derivative is used only against the product test in V. -/
theorem weak_partial_mul_cutoff (hv : weak_partial V v w i) (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ V) (hU : IsOpen U) (hVU : V ⊆ U) :
    weak_partial U (fun x => v x * χ x)
      (fun x => w x * χ x + v x * fderiv ℝ χ x (EuclideanSpace.single i 1)) i := by
  obtain ⟨hV, hv, hw, he⟩ := hv
  let e : Point n := EuclideanSpace.single i 1
  have hd : Continuous (fun x => fderiv ℝ χ x e) :=
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hvc := integrable_mul_cutoff hv hχ.continuous hc hs
  have hwc := integrable_mul_cutoff hw hχ.continuous hc hs
  have hvd := integrable_mul_cutoff hv hd (hc.fderiv_apply ℝ e)
    ((tsupport_fderiv_apply_subset ℝ e).trans hs)
  refine ⟨hU, hvc.locallyIntegrable.locallyIntegrableOn U,
    (hwc.add hvd).locallyIntegrable.locallyIntegrableOn U, ?_⟩
  intro ψ hψ hcψ _
  have htest := he (fun x => χ x * ψ x) (hχ.mul hψ) hc.mul_right
    (tsupport_mul_subset_left.trans hs)
  have hψtop := hψ.continuous.memLp_top_of_hasCompactSupport hcψ volume
  have hdψ : Continuous (fun x => fderiv ℝ ψ x e) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have htop := hdψ.memLp_top_of_hasCompactSupport (hcψ.fderiv_apply ℝ e) volume
  have hA : IntegrableOn (fun x => v x * χ x * fderiv ℝ ψ x e) V :=
    (hvc.mul_of_top_left htop).integrableOn
  have hB : IntegrableOn (fun x => v x * fderiv ℝ χ x e * ψ x) V :=
    (hvd.mul_of_top_left hψtop).integrableOn
  have hC : IntegrableOn (fun x => w x * χ x * ψ x) V :=
    (hwc.mul_of_top_left hψtop).integrableOn
  have hsplit : (∫ x in V, v x * fderiv ℝ (fun y => χ y * ψ y) x e) =
      (∫ x in V, v x * χ x * fderiv ℝ ψ x e) + ∫ x in V, v x * fderiv ℝ χ x e * ψ x := by
    rw [← integral_add hA hB]
    apply setIntegral_congr_fun hV.measurableSet
    intro x _
    dsimp only
    rw [fderiv_fun_mul (hχ.differentiable (by simp) x) (hψ.differentiable (by simp) x)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hright : (∫ x in V, w x * (χ x * ψ x)) = ∫ x in V, w x * χ x * ψ x :=
    setIntegral_congr_fun hV.measurableSet fun x _ => (mul_assoc _ _ _).symm
  rw [hsplit, hright] at htest
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet hVU (fun x hx => by
        dsimp only
        rw [image_eq_zero_of_notMem_tsupport (mt (@hs x) hx.2), mul_zero, zero_mul]),
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet hVU (fun x hx => by
        dsimp only
        have hn := mt (@hs x) hx.2
        rw [image_eq_zero_of_notMem_tsupport hn, fderiv_of_notMem_tsupport ℝ hn, zero_apply,
          mul_zero, mul_zero, add_zero, zero_mul])]
  simp only [add_mul]
  rw [integral_add hC hB]
  linarith only [htest]

end EndpointFN.Foundation

end
