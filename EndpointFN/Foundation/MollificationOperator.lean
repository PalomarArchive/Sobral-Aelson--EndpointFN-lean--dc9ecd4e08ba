module

public import EndpointFN.Frozen.Elliptic
public import EndpointFN.Frozen.HasHessian
public import EndpointFN.Frozen.SobolevTest
import EndpointFN.Foundation.Mollification
import EndpointFN.Foundation.PucciBounds
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Approximation of the elliptic operator on a weak Hessian

The Lipschitz bound from ellipticity converts entrywise Lᵖ approximation into
Lᵖ approximation of the residual. Measurability of a symmetric matrix field is
deduced from its finitely many entries with the original product topology.
-/

public section

open MeasureTheory Set Filter
open scoped ContDiff ENNReal

namespace EndpointFN.Foundation

variable {n : ℕ} {p ε l L : ℝ} {U K : Set (Point n)} {v : Point n → ℝ}
  {F : Sym n → ℝ} {H W : Point n → Sym n} {μ : Measure (Point n)}

/-- Coordinatewise a.e. strong measurability suffices for a symmetric field. -/
theorem aestronglyMeasurable_sym_of_entries
    (hH : ∀ i j, AEStronglyMeasurable (fun x => (H x).val i j) μ) :
    AEStronglyMeasurable H μ := by
  let T : Set (Fin n → Fin n → ℝ) := {A | IsSelfAdjoint (Matrix.of A)}
  let G := fun x i j => (H x).val i j
  have hm : AEMeasurable G μ :=
    aemeasurable_pi_iff.mpr fun i => aemeasurable_pi_iff.mpr fun j =>
      (hH i j).aemeasurable
  have hh : AEMeasurable (Set.codRestrict G T (fun x => (H x).property)) μ :=
    hm.subtype_mk
  exact hh.aestronglyMeasurable

/-- The operator difference is controlled by the sum of the entrywise errors. -/
theorem elliptic_abs_sub_le_sum (hF : elliptic l L F) (hl : 0 ≤ l) (hL : 0 ≤ L)
    (X Y : Sym n) :
    |F X - F Y| ≤ L * n * ∑ i, ∑ j, ‖X.val i j - Y.val i j‖ := by
  apply (elliptic_abs_sub_le_mul_sqrt_sum_sq hF hl hL X Y).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hL (Nat.cast_nonneg n))
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  apply le_trans _ (Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => by positivity))
  refine Finset.sum_le_sum fun i _ => ?_
  simpa only [Real.norm_eq_abs, sq_abs] using
    (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      (f := fun j => ‖X.val i j - Y.val i j‖) (fun _ _ => norm_nonneg _))

/-- An Lᵖ estimate for the operator error in terms of the individual Hessian entries. -/
theorem eLpNorm_elliptic_sub_le_sum (hp : 1 ≤ p) (hF : elliptic l L F)
    (hl : 0 ≤ l) (hL : 0 ≤ L)
    (hW : ∀ i j, AEStronglyMeasurable (fun x => (W x).val i j) μ)
    (hH : ∀ i j, AEStronglyMeasurable (fun x => (H x).val i j) μ) :
    eLpNorm (fun x => F (W x) - F (H x)) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (L * n) * ∑ i, ∑ j,
        eLpNorm (fun x => (W x).val i j - (H x).val i j) (ENNReal.ofReal p) μ := by
  have hp₁ : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hm : AEStronglyMeasurable (fun x => F (W x) - F (H x)) μ :=
    (hF.1.comp_aestronglyMeasurable (aestronglyMeasurable_sym_of_entries hW)).sub
      (hF.1.comp_aestronglyMeasurable (aestronglyMeasurable_sym_of_entries hH))
  let E := fun i j x => ‖(W x).val i j - (H x).val i j‖
  have hb (x) : ‖F (W x) - F (H x)‖ ≤ L * n * ‖(∑ i, ∑ j, E i j) x‖ := by
    simp only [Finset.sum_apply, Real.norm_eq_abs]
    exact (elliptic_abs_sub_le_sum hF hl hL (W x) (H x)).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg hL (Nat.cast_nonneg n)))
  apply (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm (Eventually.of_forall hb) _).trans
  apply mul_le_mul' le_rfl
  refine (eLpNorm_sum_le hp₁).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (eLpNorm_sum_le hp₁).trans (Finset.sum_le_sum fun j _ => ?_)
  exact (eLpNorm_norm _ ((hW i j).sub (hH i j))).le

/-- A smooth approximation can simultaneously control uniform function error
and the Lᵖ error of the elliptic residual on the same compact interior set. -/
theorem exists_smooth_operator_approximation (hp : 1 ≤ p) (hF : elliptic l L F)
    (hl : 0 ≤ l) (hL : 0 ≤ L) (hv : sobolev_test p U v H) (hK : IsCompact K)
    (hKU : K ⊆ U) (hε : 0 < ε) :
    ∃ w : Point n → ℝ, ∃ W : Point n → Sym n, ContDiff ℝ ∞ w ∧ Continuous W ∧
      (∀ x, has_hessian w x (W x)) ∧ (∀ x ∈ K, |w x - v x| < ε) ∧
      eLpNorm (fun x => F (W x) - F (H x)) (ENNReal.ofReal p)
        (volume.restrict K) < ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, hδε⟩ := exists_pos_mul_lt hε (L * n * n * n)
  obtain ⟨w, W, hw, hW, hWH, hu, he⟩ :=
    exists_smooth_approximation_of_sobolev_test hp hv hK hKU (lt_min hε hδ)
  refine ⟨w, W, hw, hW, hWH, fun x hx => (hu x hx).trans_le (min_le_left _ _), ?_⟩
  obtain ⟨_, hd⟩ := hv.2.2.2.2
  have hHij (i j) := (((hd i).2.2 j).1.2.2 K hK hKU).aestronglyMeasurable
  have hWij (i j) : Continuous (fun x => (W x).val i j) := by
    have hc : Continuous (fun x i j => (W x).val i j) := hW.subtype_val
    exact continuous_pi_iff.mp (continuous_pi_iff.mp hc i) j
  apply (eLpNorm_elliptic_sub_le_sum hp hF hl hL
    (fun i j => (hWij i j).aestronglyMeasurable) hHij).trans_lt
  calc
    _ ≤ ENNReal.ofReal (L * n) * ∑ _ : Fin n, ∑ _ : Fin n, ENNReal.ofReal δ :=
      mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        (he i j).le.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
    _ = ENNReal.ofReal (L * n * n * n * δ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp only [mul_assoc, ENNReal.ofReal_mul hL,
        ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
    _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).mpr hδε

end EndpointFN.Foundation

end
