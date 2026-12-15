module

public import EndpointFN.Frozen.SobolevTest
public import EndpointFN.Frozen.HasHessian
import EndpointFN.Foundation.Hessian
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Classical derivatives as weak derivatives

For the zero-datum equation, all integrability and differentiability assumptions
on the classical test are local to the given open set. The compact-support argument
uses integration by parts for the coordinate identities of `weak_partial`.
-/

public section

open MeasureTheory Set
open scoped ContDiff Topology

namespace EndpointFN.Foundation

variable {n : ℕ} {p : ℝ} {U : Set (Point n)} {v w : Point n → ℝ}

/-- On compact subsets of its open domain a continuous function lies in every local Lᵖ. -/
theorem local_lp_of_continuousOn (hp : 0 < p) (hU : IsOpen U) (hv : ContinuousOn v U) :
    local_lp p U v := by
  refine ⟨hp, hU, ?_⟩
  intro K hK hKU
  let : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_ne_top
  have hcont := hv.mono hKU
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  exact MemLp.of_bound (hcont.aestronglyMeasurable hK.measurableSet) C
    ((ae_restrict_mem hK.measurableSet).mono fun x hx => hC x hx)

private theorem integrable_mul_of_tsupport_subset {ψ : Point n → ℝ} (hv : ContinuousOn v U)
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U) :
    Integrable (fun x => v x * ψ x) := by
  have hi : IntegrableOn (fun x => v x * ψ x) (tsupport ψ) :=
    ((hv.mono hs).mul hψ.continuousOn).integrableOn_compact hc
  apply hi.integrable_of_forall_notMem_eq_zero
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

/-- Any representative agreeing on the open set with a C¹ coordinate derivative is
a weak derivative there. Neither factor needs boundary values. -/
theorem weak_partial_of_contDiffOn (hU : IsOpen U) (hv : ContDiffOn ℝ 1 v U) (i : Fin n)
    (hw : EqOn w (fun x => fderiv ℝ v x (EuclideanSpace.single i 1)) U) :
    weak_partial U v w i := by
  let e : Point n := EuclideanSpace.single i 1
  have hd : ContinuousOn (fun x => fderiv ℝ v x e) U :=
    (hv.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  refine ⟨hU, hv.continuousOn.locallyIntegrableOn hU.measurableSet,
    (hd.congr hw).locallyIntegrableOn hU.measurableSet, ?_⟩
  intro ψ hψ hc hs
  have hleft : Integrable (fun x => v x * fderiv ℝ ψ x e) :=
    integrable_mul_of_tsupport_subset hv.continuousOn
      ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hc.fderiv_apply ℝ e) ((tsupport_fderiv_apply_subset ℝ e).trans hs)
  have hright := integrable_mul_of_tsupport_subset hd hψ.continuous hc hs
  have hprod := integrable_mul_of_tsupport_subset hv.continuousOn hψ.continuous hc hs
  have hderiv : (∫ x in U, w x * ψ x) = ∫ x in U, fderiv ℝ v x e * ψ x :=
    setIntegral_congr_fun hU.measurableSet fun x hx => congrArg (· * ψ x) (hw hx)
  rw [hderiv, setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_)]
  · exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hright hleft hprod
      (fun x hx => (hv.differentiableOn_one x (hs hx)).differentiableAt (hU.mem_nhds (hs hx)))
      (fun x _ => hψ.differentiable (by simp) x)
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), mul_zero]
  · rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (hs h))]
    simp only [zero_apply, mul_zero]

/-- The classical Hessian field of a C² function realizes its local Sobolev test
for every positive finite exponent. -/
theorem sobolev_test_of_contDiffOn {H : Point n → Sym n} (hp : 0 < p) (hU : IsOpen U)
    (hv : ContDiffOn ℝ 2 v U) (hH : ∀ x ∈ U, has_hessian v x (H x)) :
    sobolev_test p U v H := by
  let d := fun (i : Fin n) (x : Point n) => fderiv ℝ v x (EuclideanSpace.single i 1)
  refine ⟨hp, hU, hv.continuousOn, local_lp_of_continuousOn hp hU hv.continuousOn, d, ?_⟩
  intro i
  have hd : ContDiffOn ℝ 1 (d i) U := contDiffOn_fderiv_single hU hv i
  refine ⟨local_lp_of_continuousOn hp hU hd.continuousOn,
    weak_partial_of_contDiffOn hU (hv.of_le (by norm_num)) i (fun _ _ => rfl), ?_⟩
  intro j
  have heq : EqOn (fun x => (H x).val i j)
      (fun x => fderiv ℝ (d i) x (EuclideanSpace.single j 1)) U :=
    fun x hx => (fderiv_single_fderiv_single_eq (hH x hx) i j).symm
  refine ⟨local_lp_of_continuousOn hp hU ?_, weak_partial_of_contDiffOn hU hd j heq⟩
  exact ((hd.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const).congr heq

/-- Near a C² contact point, a continuous weak Hessian can be chosen that agrees
with the prescribed classical Hessian at the contact and is classical throughout. -/
theorem exists_sobolev_test_of_contDiffAt {x : Point n} {H : Sym n}
    (hp : 0 < p) (hU : IsOpen U) (hx : x ∈ U) (hv : ContDiffAt ℝ 2 v x)
    (hH : has_hessian v x H) :
    ∃ V : Set (Point n), IsOpen V ∧ V ⊆ U ∧ x ∈ V ∧
      ∃ K : Point n → Sym n, ContinuousOn K V ∧ K x = H ∧
        (∀ y ∈ V, has_hessian v y (K y)) ∧ sobolev_test p V v K := by
  obtain ⟨W, hW, hvW⟩ := hv.contDiffOn le_rfl (by simp)
  obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.mp (Filter.inter_mem (hU.mem_nhds hx) hW)
  have hvV := hvW.mono (hV.trans inter_subset_right)
  obtain ⟨K, hK, hKH⟩ := exists_continuous_hessian hVo hvV
  exact ⟨V, hVo, hV.trans inter_subset_left, hxV, K, hK, has_hessian_unique (hKH x hxV) hH,
    hKH, sobolev_test_of_contDiffOn hp hVo hvV hKH⟩

end EndpointFN.Foundation

end
