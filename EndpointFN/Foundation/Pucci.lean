module

public import EndpointFN.Frozen.InFamily
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus

/-!
# Spectral identities for Pucci operators

For the operators in §2, scalar multiplication acts on the multiset of roots
of the characteristic polynomial. This handles repeated eigenvalues and sign reversal.
-/

public section

namespace EndpointFN.Foundation

variable {n : ℕ} {l L : ℝ} {G : Sym n → ℝ}

/-- Scale every eigenvalue inside a spectral sum, with multiplicities. -/
theorem sum_eigenvalues_smul (c : ℝ) (X : Sym n) (f : ℝ → ℝ) :
    (∑ i, f ((show (c • X).val.IsHermitian from (c • X).property).eigenvalues i)) =
      ∑ i, f (c * (show X.val.IsHermitian from X.property).eigenvalues i) := by
  have hX : X.val.IsHermitian := X.property
  have hcX : (c • X).val.IsHermitian := (c • X).property
  have hpoly := hX.charpoly_cfc_eq (fun x => c • x)
  rw [cfc_smul_id (R := ℝ) c X.val hX.isSelfAdjoint, ← selfAdjoint.val_smul c X] at hpoly
  have hroots := hcX.roots_charpoly_eq_eigenvalues
  rw [hpoly, Polynomial.roots_prod] at hroots
  · simpa only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, RCLike.ofReal_real_eq_id,
      id_eq, Multiset.map_map, Function.comp_def, smul_eq_mul,
      Finset.sum_eq_multiset_sum] using
      congrArg (fun s => (Multiset.map f s).sum) hroots.symm
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _

/-- Both Pucci operators are positively homogeneous, including at zero. -/
theorem pucci_smul {c : ℝ} (pos neg : ℝ) (X : Sym n) (hc : 0 ≤ c) :
    pucci pos neg (c • X) = c * pucci pos neg X := by
  have hmax (e : ℝ) : max (c * e) 0 = c * max e 0 := by
    rw [mul_max_of_nonneg _ _ hc, mul_zero]
  have hmin (e : ℝ) : min (c * e) 0 = c * min e 0 := by
    rw [mul_min_of_nonneg _ _ hc, mul_zero]
  unfold pucci
  dsimp only
  rw [sum_eigenvalues_smul c X (max · 0), sum_eigenvalues_smul c X (min · 0)]
  simp only [hmax, hmin, ← Finset.mul_sum]
  rw [mul_left_comm pos c, mul_left_comm neg c, mul_add]

/-- Negation exchanges the two Pucci weights. -/
theorem pucci_neg (pos neg : ℝ) (X : Sym n) :
    pucci pos neg (-X) = -pucci neg pos X := by
  have hmax (e : ℝ) : max (-e) 0 = -min e 0 := by
    simpa only [neg_zero] using max_neg_neg e 0
  have hmin (e : ℝ) : min (-e) 0 = -max e 0 := by
    simpa only [neg_zero] using min_neg_neg e 0
  rw [← neg_one_smul ℝ X]
  unfold pucci
  dsimp only
  rw [sum_eigenvalues_smul (-1) X (max · 0), sum_eigenvalues_smul (-1) X (min · 0)]
  simp only [neg_one_mul, hmax, hmin, Finset.sum_neg_distrib, mul_neg, neg_add_rev]

/-- With equal weights, the weighted spectral sum is the weighted trace. -/
theorem pucci_same (c : ℝ) (X : Sym n) : pucci c c X = c * X.val.trace := by
  have hX : X.val.IsHermitian := X.property
  unfold pucci
  dsimp only
  rw [← mul_add, ← Finset.sum_add_distrib, hX.trace_eq_sum_eigenvalues]
  simp only [max_add_min, add_zero, RCLike.ofReal_real_eq_id, id_eq]

/-- On a positive semidefinite matrix only the positive weight contributes. -/
theorem pucci_of_posSemidef (pos neg : ℝ) {X : Sym n} (hX : X.val.PosSemidef) :
    pucci pos neg X = pos * X.val.trace := by
  unfold pucci
  dsimp only
  rw [hX.isHermitian.trace_eq_sum_eigenvalues]
  simp only [max_eq_left (hX.eigenvalues_nonneg _), min_eq_right (hX.eigenvalues_nonneg _),
    Finset.sum_const_zero, mul_zero, add_zero, RCLike.ofReal_real_eq_id, id_eq]

/-- The positive coefficient acts monotonically and the negative one antitonically. -/
theorem pucci_mono_weights {p q p' q' : ℝ} (hp : p ≤ p') (hq : q' ≤ q) (X : Sym n) :
    pucci p q X ≤ pucci p' q' X := by
  unfold pucci
  dsimp only
  exact add_le_add
    (mul_le_mul_of_nonneg_right hp (Finset.sum_nonneg fun _ _ => le_max_right _ _))
    (mul_le_mul_of_nonpos_right hq (Finset.sum_nonpos fun _ _ => min_le_right _ _))

/-- Every multiple of the trace with coefficient in the ellipticity interval is admissible. -/
theorem in_family_mul_trace {c : ℝ} (hl : l ≤ c) (hL : c ≤ L) :
    in_family l L (fun X : Sym n => c * X.val.trace) := by
  refine ⟨⟨continuous_const.mul continuous_subtype_val.matrix_trace, ?_⟩, ?_⟩
  · intro X Y
    have heq : c * X.val.trace - c * Y.val.trace = pucci c c (X - Y) := by
      rw [pucci_same, ← mul_sub, ← Matrix.trace_sub]
      rfl
    rw [heq]
    exact ⟨pucci_mono_weights hl hL _, pucci_mono_weights hL hl _⟩
  · change c * Matrix.trace (0 : Matrix (Fin n) (Fin n) ℝ) = 0
    rw [Matrix.trace_zero, mul_zero]

/-- Ellipticity bounds increments on the positive semidefinite cone by weighted traces. -/
theorem elliptic_add_bounds (hG : elliptic l L G) (X : Sym n) {H : Sym n}
    (hH : H.val.PosSemidef) :
    l * H.val.trace ≤ G (X + H) - G X ∧ G (X + H) - G X ≤ L * H.val.trace := by
  have h := hG.2 (X + H) X
  rwa [add_sub_cancel_left, pucci_of_posSemidef _ _ hH, pucci_of_posSemidef _ _ hH] at h

/-- An elliptic operator with nonnegative lower coefficient preserves the matrix order. -/
theorem elliptic_mono (hG : elliptic l L G) (hl : 0 ≤ l) (A B : Sym n)
    (h : (B.val - A.val).PosSemidef) : G A ≤ G B := by
  have hAB : (B - A).val.PosSemidef := h
  have hb := (hG.2 B A).1
  rw [pucci_of_posSemidef _ _ hAB] at hb
  exact sub_nonneg.mp ((mul_nonneg hl hAB.trace_nonneg).trans hb)

/-- A positive change of scale preserves continuity, both ellipticity bounds and normalization. -/
theorem in_family_rescale (hG : in_family l L G) {c : ℝ} (hc : 0 < c) :
    in_family l L (fun X => c * G (c⁻¹ • X)) := by
  have hcont : Continuous (fun X : Sym n => c⁻¹ • X) := by
    apply continuous_induced_rng.mpr
    change Continuous (fun X : Sym n => c⁻¹ • X.val)
    exact (show Continuous (fun X : Sym n => X.val) from continuous_subtype_val).const_smul c⁻¹
  refine ⟨⟨continuous_const.mul (hG.1.1.comp hcont), ?_⟩, ?_⟩
  · intro X Y
    have h := hG.1.2 (c⁻¹ • X) (c⁻¹ • Y)
    rw [← smul_sub, pucci_smul _ _ _ (inv_nonneg.mpr hc.le),
      pucci_smul _ _ _ (inv_nonneg.mpr hc.le)] at h
    rw [← mul_sub]
    exact ⟨(inv_mul_le_iff₀ hc).mp h.1, (le_inv_mul_iff₀ hc).mp h.2⟩
  · simp only [smul_zero, hG.2, mul_zero]

/-- Reversing the signs of the input and output preserves the family. -/
theorem in_family_neg (hG : in_family l L G) :
    in_family l L (fun X => -G (-X)) := by
  refine ⟨⟨(hG.1.1.comp continuous_id.neg).neg, ?_⟩, ?_⟩
  · intro X Y
    simpa only [neg_sub_neg] using hG.1.2 (-Y) (-X)
  · simp only [neg_zero, hG.2]

end EndpointFN.Foundation

end
