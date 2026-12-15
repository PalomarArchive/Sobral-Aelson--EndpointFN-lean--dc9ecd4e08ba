module

public import EndpointFN.Foundation.SymmetricJet
import EndpointFN.Foundation.ContactDeterminant
public import EndpointFN.Foundation.Pucci
import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.Order.Star.Real

/-! # The Jacobian at a contact of smaller opening

The arithmetic mean of eigenvalues retains the dimension factor. As the
old opening tends to zero the Jacobian bound tends to the exact volume
scaling of the new opening.
-/

public section

open MeasureTheory Set Metric
open scoped RealInnerProductSpace

namespace EndpointFN.Foundation

variable {n : ℕ} {a b l L : ℝ} {A : Point n →L[ℝ] Point n}

theorem abs_det_le_mean_trace_pow (hn : 0 < n) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) : |M.det| ≤ (M.trace / n) ^ n := by
  let e := hM.isHermitian.eigenvalues
  have hd : M.det = ∏ i, e i := by
    simpa only [RCLike.ofReal_real_eq_id,id_eq] using hM.isHermitian.det_eq_prod_eigenvalues
  have ht : M.trace = ∑ i, e i := by
    simpa only [RCLike.ofReal_real_eq_id,id_eq] using hM.isHermitian.trace_eq_sum_eigenvalues
  have ham := Real.geom_mean_le_arith_mean Finset.univ (fun _ : Fin n => (1:ℝ)) e
    (fun _ _ => zero_le_one) (by simp [hn]) (fun i _ => hM.eigenvalues_nonneg i)
  simp only [Real.rpow_one,one_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,← hd,← ht] at ham
  have h := pow_le_pow_left₀ (Real.rpow_nonneg hM.det_nonneg _) ham n
  rwa [Real.rpow_inv_natCast_pow hM.det_nonneg hn.ne',← abs_of_nonneg hM.det_nonneg] at h

theorem smul_id_symmetric (a : ℝ) (v w : Point n) :
    ⟪(a • ContinuousLinearMap.id ℝ (Point n)) v,w⟫ =
    ⟪(a • ContinuousLinearMap.id ℝ (Point n)) w,v⟫ := by
  simp only [smul_apply, ContinuousLinearMap.id_apply,
    real_inner_smul_left,real_inner_comm v w]

theorem matrixOfSymmetric_smul_id (a : ℝ) :
    matrixOfSymmetric (a • ContinuousLinearMap.id ℝ (Point n)) (smul_id_symmetric a) =
      a • (1 : Sym n) := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  change ⟪a • EuclideanSpace.single i (1:ℝ),EuclideanSpace.single j (1:ℝ)⟫ =
    (a • (1 : Matrix (Fin n) (Fin n) ℝ)) i j
  simp [Matrix.one_apply,real_inner_smul_left,EuclideanSpace.inner_single_left,PiLp.single_apply]

theorem aperture_det_le (hn : 0 < n) (hl : 0 < l)
    (hb : 0 ≤ b) (hba : b ≤ a) (hA : ∀ v w, ⟪A v,w⟫ = ⟪A w,v⟫)
    (hF : elliptic l L (pucci L l : Sym n → ℝ))
    (hs : 0 ≤ pucci L l (matrixOfSymmetric A hA))
    (horder : ∀ v, ⟪A v,v⟫ ≤ b * ‖v‖^2) :
    |(A - a • ContinuousLinearMap.id ℝ (Point n)).det| ≤
      (a + (L/l)*b)^n := by
  let X := matrixOfSymmetric A hA
  have hps (d : ℝ) (hd : b ≤ d) : (d • (1:Sym n) - X).val.PosSemidef := by
    rw [← matrixOfSymmetric_smul_id]
    apply posSemidef_sub_matrixOfSymmetric
    intro v
    simp only [smul_apply,ContinuousLinearMap.id_apply,
      real_inner_smul_left,real_inner_self_eq_norm_sq]
    exact (horder v).trans (mul_le_mul_of_nonneg_right hd (sq_nonneg _))
  have htrace (d : ℝ) : (d • (1:Sym n)).val.trace = d*n := by
    change Matrix.trace (d • (1 : Matrix (Fin n) (Fin n) ℝ)) = _
    rw [Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin,smul_eq_mul]
  have ht (d : ℝ) : (d • (1:Sym n) - X).val.trace = d*n - X.val.trace :=
    (Matrix.trace_sub _ _).trans (congrArg (· - X.val.trace) (htrace d))
  have he := (elliptic_add_bounds hF X (hps b le_rfl)).1
  change l * (b • (1:Sym n) - X).val.trace ≤ pucci L l (X+(b • (1:Sym n)-X)) - pucci L l X at he
  have hpos : (b • (1:Sym n)).val.PosSemidef := Matrix.PosSemidef.one.smul hb
  rw [ht,add_sub_cancel,pucci_of_posSemidef _ _ hpos,htrace] at he
  rw [abs_det_sub_eq_abs_det_matrixOfSymmetric hA (smul_id_symmetric a),matrixOfSymmetric_smul_id]
  refine (abs_det_le_mean_trace_pow hn (hps a hba)).trans (pow_le_pow_left₀
    (div_nonneg (hps a hba).trace_nonneg (by positivity)) ?_ n)
  rw [ht,div_le_iff₀ (by positivity : 0 < (n:ℝ))]
  apply le_of_mul_le_mul_left _ hl
  change 0 ≤ pucci L l X at hs
  field_simp
  nlinarith only [he,hs,mul_nonneg (mul_nonneg hl.le hb) (Nat.cast_nonneg (α:=ℝ) n)]

end EndpointFN.Foundation
end
