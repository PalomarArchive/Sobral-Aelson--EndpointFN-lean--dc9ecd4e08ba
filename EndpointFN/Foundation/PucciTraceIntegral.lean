module

public import EndpointFN.Foundation.PucciTrace
public import EndpointFN.Foundation.PerronBasic
import EndpointFN.Foundation.Hessian
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.Linarith

/-! # An integrable majorant for the Hessian on the inner ball

A nonnegative cutoff times the trace controls directional derivatives. Two
integrations by parts in each coordinate move the derivatives onto the cutoff.
The resulting mass bound depends only on the size of the function.
-/

public section

open MeasureTheory Metric Set
open scoped ContDiff

namespace EndpointFN.Foundation

variable {n : ℕ} {l L M : ℝ} {u χ : Point n → ℝ}

private noncomputable def diff2 (u : Point n → ℝ) (e x : Point n) :=
  fderiv ℝ (fun z => fderiv ℝ u z e) x e

private theorem continuous_diff2 (hu : ContDiff ℝ ∞ u) (e : Point n) :
    Continuous (diff2 u e) := by
  have hd : ContDiff ℝ ∞ (fun z => fderiv ℝ u z e) :=
    (hu.fderiv_right (by simp)).clm_apply contDiff_const
  exact (hd.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem integral_diff2_mul_le (hu : ContDiff ℝ ∞ u) (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hb : ∀ x ∈ tsupport χ, |u x| ≤ M) (e : Point n) :
    (∫ x, diff2 u e x * χ x) ≤ (∫ x, |diff2 χ e x|) * M := by
  let d := fun (w : Point n → ℝ) (x : Point n) => fderiv ℝ w x e
  have hdu : ContDiff ℝ ∞ (d u) := (hu.fderiv_right (by simp)).clm_apply contDiff_const
  have hdχ : ContDiff ℝ ∞ (d χ) := (hχ.fderiv_right (by simp)).clm_apply contDiff_const
  have hdc : HasCompactSupport (d χ) := hc.fderiv_apply ℝ e
  have hddc : HasCompactSupport (diff2 χ e) := hdc.fderiv_apply ℝ e
  have ha : Integrable (fun x => diff2 u e x * χ x) :=
    ((continuous_diff2 hu e).mul hχ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have hb' : Integrable (fun x => d u x * d χ x) :=
    (hdu.continuous.mul hdχ.continuous).integrable_of_hasCompactSupport hdc.mul_left
  have hc' : Integrable (fun x => u x * diff2 χ e x) :=
    (hu.continuous.mul (continuous_diff2 hχ e)).integrable_of_hasCompactSupport hddc.mul_left
  have h1 : (∫ x, d u x * d χ x) = -(∫ x, diff2 u e x * χ x) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := d u) (g := χ) (v := e) ha hb'
      ((hdu.continuous.mul hχ.continuous).integrable_of_hasCompactSupport hc.mul_left)
      (fun x _ => hdu.differentiable (by simp) x) (fun x _ => hχ.differentiable (by simp) x)
  have h2 : (∫ x, u x * diff2 χ e x) = -(∫ x, d u x * d χ x) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := u) (g := d χ) (v := e) hb' hc'
      ((hu.continuous.mul hdχ.continuous).integrable_of_hasCompactSupport hdc.mul_left)
      (fun x _ => hu.differentiable (by simp) x) (fun x _ => hdχ.differentiable (by simp) x)
  rw [h1, neg_neg] at h2
  rw [← h2, ← integral_mul_const]
  apply integral_mono hc'
    (((continuous_diff2 hχ e).integrable_of_hasCompactSupport hddc).abs.mul_const M)
  intro x
  by_cases hx : x ∈ tsupport χ
  · apply (le_abs_self _).trans
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hb x hx) (abs_nonneg _)
  · have he : x ∉ tsupport (d χ) := fun h => hx (tsupport_fderiv_apply_subset ℝ e h)
    have hz : diff2 χ e x = 0 := by
      change fderiv ℝ (d χ) x e = 0
      rw [fderiv_of_notMem_tsupport ℝ he, zero_apply]
    simp only [hz, mul_zero, abs_zero, zero_mul, le_refl]

/-- One constant bounds the total mass for every smooth minimal Pucci subsolution.
The majorant vanishes outside the three-quarter ball. -/
theorem exists_pucci_hessian_majorant (n : ℕ) (hl : 0 < l) (hlL : l < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Point n → ℝ, ContDiff ℝ ∞ u →
      ordinary_subsolution (pucci l L) (ball 0 (3/4)) u →
      ∀ M : ℝ, 0 ≤ M → (∀ x ∈ closedBall (0 : Point n) (3/4), |u x| ≤ M) →
      ∃ T : Point n → ℝ, Continuous T ∧ Integrable T ∧ (∀ x, 0 ≤ T x) ∧
        (∫ x, T x) ≤ C * M ∧
        ∀ x ∈ closedBall (0 : Point n) (5/8), ∀ y : Point n,
          |fderiv ℝ (fderiv ℝ u) x y y| ≤ ‖y‖ ^ 2 * T x := by
  let ψ : ContDiffBump (0 : Point n) := ⟨5/8, 11/16, by norm_num, by norm_num⟩
  let e : Fin n → Point n := fun i => EuclideanSpace.single i 1
  let D := ∑ i, ∫ x, |diff2 ψ (e i) x|
  let k := (L+l) / (L-l)
  have hk : 0 < k := div_pos (add_pos (hl.trans hlL) hl) (sub_pos.mpr hlL)
  refine ⟨k * max 1 D, mul_pos hk (lt_max_of_lt_left one_pos), ?_⟩
  intro u hu hsub M hM hb
  have hu₂ : ContDiff ℝ 2 u := hu.of_le (by simp)
  obtain ⟨H, hH, hh⟩ := exists_continuous_hessian isOpen_univ hu₂.contDiffOn
  have htr : Continuous (fun x => (H x).val.trace) :=
    (continuous_subtype_val.comp (continuousOn_univ.mp hH)).matrix_trace
  have hs (x : Point n) (hx : x ∈ ball 0 (3/4)) : 0 ≤ pucci l L (H x) := by
    apply hsub.2.2 x hx u hu₂.contDiffAt _ (hh x (mem_univ x))
    rw [sub_self]
    exact Filter.Eventually.of_forall fun _ => le_rfl
  have hsup : tsupport ψ ⊆ ball (0 : Point n) (3/4) := by
    rw [ψ.tsupport_eq]
    exact closedBall_subset_ball (by norm_num [ψ])
  let T := fun x => k * ((H x).val.trace * ψ x)
  have htc : Continuous T := continuous_const.mul (htr.mul ψ.continuous)
  refine ⟨T, htc, htc.integrable_of_hasCompactSupport
    (ψ.hasCompactSupport.mul_left.mul_left), ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ tsupport ψ
    · exact mul_nonneg hk.le
        (mul_nonneg (trace_nonneg_of_pucci_min hl hlL.le (hs x (hsup hx))) ψ.nonneg)
    · simp only [T, image_eq_zero_of_notMem_tsupport hx, mul_zero, le_refl]
  · have hid (x) : (H x).val.trace * ψ x = ∑ i, diff2 u (e i) x * ψ x := by
      rw [← Finset.sum_mul]
      have he (i : Fin n) : diff2 u (e i) x = (H x).val i i :=
        fderiv_single_fderiv_single_eq (hh x (mem_univ x)) i i
      simp only [he]
      rfl
    have hi (i) : Integrable (fun x => diff2 u (e i) x * ψ x) :=
      ((continuous_diff2 hu (e i)).mul ψ.continuous).integrable_of_hasCompactSupport
        ψ.hasCompactSupport.mul_left
    unfold T
    simp_rw [hid]
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hk.le
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right 1 D) hM)
    unfold D
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => integral_diff2_mul_le hu ψ.contDiff ψ.hasCompactSupport
      (fun x hx => hb x (ball_subset_closedBall (hsup hx))) (e i)
  · intro x hx y
    have hx' : x ∈ ball (0 : Point n) (3/4) := closedBall_subset_ball (by norm_num) hx
    unfold T
    rw [ψ.one_of_mem_closedBall hx, mul_one]
    exact abs_snd_fderiv_le_trace hlL (hh x (mem_univ x)) (hs x hx') y

end EndpointFN.Foundation

end
