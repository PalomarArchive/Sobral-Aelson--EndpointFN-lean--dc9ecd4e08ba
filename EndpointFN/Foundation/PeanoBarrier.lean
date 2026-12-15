module

public import EndpointFN.Foundation.SymmetricJet
public import EndpointFN.Foundation.PerronRhsBasic
public import EndpointFN.Frozen.Pucci
public import EndpointFN.Frozen.WeakPartial
import EndpointFN.Foundation.PeanoWeak
import EndpointFN.Foundation.PucciFamily
import EndpointFN.Foundation.RhsComparison
import EndpointFN.Foundation.SupConvolutionRhs
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! # From viscosity supersolutions with quadratic expansions to strong barriers

The lower test inequality fixes the sign of the symmetric coefficient.
Termwise coordinate identification uses the very same coefficient field
for the weak Hessian and the almost everywhere inequality.
-/

public section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal RealInnerProductSpace

namespace EndpointFN.Foundation

variable {n : ℕ} {U : Set (Point n)} {u g : Point n → ℝ}

/-- The lower-contact sign at a point of second-order expansion. -/
theorem peano_supersolution_sign_rhs {G : Sym n → ℝ} (hG : Continuous G)
    (hu : ordinary_supersolution_rhs G U u g) (hg : ContinuousOn g U)
    {x : Point n} (hx : x ∈ U) (d : Point n) {A : Point n →L[ℝ] Point n}
    (hA : ∀ a b, ⟪A a, b⟫ = ⟪A b, a⟫)
    (hP : ∀ ε : ℝ, 0 < ε → ∀ᶠ z in 𝓝 (0 : Point n),
      |u (x + z) - u x - ⟪d, z⟫ - (1/2 : ℝ) * ⟪A z, z⟫| ≤ ε * ‖z‖ ^ 2) :
    G (matrixOfSymmetric A hA) ≤ g x := by
  have hneg : ∀ a b, ⟪(-A) a, b⟫ = ⟪(-A) b, a⟫ := by
    intro a b
    simp only [neg_apply, inner_neg_left, hA a b]
  have he : -matrixOfSymmetric (-A) hneg = matrixOfSymmetric A hA := by
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    change -(matrixOfSymmetric (-A) hneg).val i j = _
    rw [matrixOfSymmetric_apply, matrixOfSymmetric_apply, neg_apply, inner_neg_left, neg_neg]
  have hcont : Continuous (fun X => -G (-X)) := (hG.comp continuous_id.neg).neg
  have hsub := ordinary_subsolution_rhs_dual hu
  suffices h : -g x ≤ -G (-matrixOfSymmetric (-A) hneg) by
    rw [he] at h
    exact neg_le_neg_iff.mp h
  apply peano_subsolution_sign_rhs hcont hsub hg.neg hx (-d) hneg
  intro ε hε
  have ht : Tendsto (fun y => y - x) (𝓝 x) (𝓝 0) := by
    simpa only [sub_self, id_eq] using (tendsto_id (x := 𝓝 x)).sub_const x
  filter_upwards [ht.eventually (hP ε hε)] with y hy
  rw [add_sub_cancel] at hy
  simp only [Pi.neg_apply, neg_apply, inner_neg_left]
  linarith only [(abs_le.mp hy).1]

/-- A strong barrier with the bounds needed by the continuous-data reduction.
The factor ten simultaneously covers the value and every first and second
weak derivative. -/
theorem strong_barrier_of_peano {l L p ρ K : ℝ} {b v F : Point n → ℝ}
    {d : Point n → Point n} {A : Point n → Point n →L[ℝ] Point n}
    (hp : 1 ≤ p) (hl : 0 < l) (hlL : l ≤ L) (hK : 0 < K)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hb : Continuous b) (hbc : HasCompactSupport b)
    (hU : ball 0 1 ⊆ U) (hu : ordinary_supersolution_rhs (pucci L l) U v (-b))
    (hv : ContinuousOn v (closedBall 0 2))
    (hvb : ∀ x ∈ closedBall 0 1, 0 ≤ v x ∧ v x ≤ K * (eLpNorm b n volume).toReal)
    (hF : eLpNorm F (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤
      ENNReal.ofReal K * (eLpNorm b (ENNReal.ofReal p) volume + eLpNorm b n volume))
    (hA : ∀ x a z, ⟪A x a, z⟫ = ⟪A x z, a⟫)
    (hjet : ∀ᵐ x ∂volume.restrict (ball 0 1), ‖d x‖ ≤ F x ∧
      (∀ z, ‖z‖ < ρ → |v (x + z) - v x - ⟪d x, z⟫| ≤ F x * ‖z‖ ^ 2) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ z in 𝓝 (0 : Point n),
        |v (x + z) - v x - ⟪d x, z⟫ - (1/2 : ℝ) * ⟪A x z, z⟫| ≤ ε * ‖z‖ ^ 2)) :
    ∃ (w : Point n → ℝ) (D : Fin n → Point n → ℝ) (H : Point n → Sym n),
      ContinuousOn w (closedBall 0 1) ∧
      (∀ x ∈ closedBall 0 1, 0 ≤ w x ∧ w x ≤ 10 * K * (eLpNorm b n volume).toReal) ∧
      (∀ i, weak_partial (ball 0 1) w (D i) i) ∧
      (∀ i j, weak_partial (ball 0 1) (D i) (fun x => (H x).val i j) j) ∧
      (∀ i, eLpNorm (D i) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤
        ENNReal.ofReal (10 * K) * (eLpNorm b (ENNReal.ofReal p) volume + eLpNorm b n volume)) ∧
      (∀ i j, eLpNorm (fun x => (H x).val i j) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1)) ≤
        ENNReal.ofReal (10 * K) * (eLpNorm b (ENNReal.ofReal p) volume + eLpNorm b n volume)) ∧
      (∀ᵐ x ∂volume.restrict (ball 0 1), pucci L l (H x) ≤ -b x) := by
  have hbm (q : ℝ≥0∞) : MemLp b q volume := hb.memLp_of_hasCompactSupport hbc
  have hm : MemLp F (ENNReal.ofReal p) (volume.restrict (ball 0 1)) :=
    memLp_iff.mpr (hF.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.mpr ⟨(hbm _).eLpNorm_lt_top, (hbm _).eLpNorm_lt_top⟩)))
  have hbound : 10 * eLpNorm F (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤
      ENNReal.ofReal (10 * K) * (eLpNorm b (ENNReal.ofReal p) volume + eLpNorm b n volume) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 10), mul_assoc]
    norm_num
    exact mul_le_mul_right hF _
  have hw := weak_partials_of_peano hp hρ hρ1 hv hm hA hjet
  refine ⟨v, fun i x => ⟪d x, EuclideanSpace.single i 1⟫,
    fun x => matrixOfSymmetric (A x) (hA x), hv.mono (closedBall_subset_closedBall (by norm_num)),
    ?_, fun i => (hw i).1, fun i j => ((hw i).2.2 j).1,
    fun i => (hw i).2.1.trans hbound, fun i j => ((hw i).2.2 j).2.trans hbound, ?_⟩
  · intro x hx
    have hk : K ≤ 10 * K := by linarith only [hK]
    exact ⟨(hvb x hx).1, (hvb x hx).2.trans (mul_le_mul_of_nonneg_right hk ENNReal.toReal_nonneg)⟩
  · filter_upwards [hjet, ae_restrict_mem (μ := volume) measurableSet_ball] with x hx hu_x
    exact peano_supersolution_sign_rhs (in_family_pucci_max hl hlL).1.1 hu
      hb.continuousOn.neg (hU hu_x) (d x) (hA x) hx.2.2

end EndpointFN.Foundation

end
