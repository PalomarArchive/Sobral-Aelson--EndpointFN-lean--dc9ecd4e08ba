module

public import EndpointFN.Frozen.LpSolution
public import EndpointFN.Frozen.HomogeneousSolution
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Local tests, changes of representatives and changes of exponent

The right-hand side is used only almost everywhere on the current test domain.
Raising the exponent reduces the class of admissible Sobolev tests. It does
not improve integrability of the datum, which is a separate hypothesis.
-/

public section

open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace EndpointFN.Foundation

variable {n : ℕ} {p q : ℝ} {F : Sym n → ℝ} {U V : Set (Point n)}
  {u f g : Point n → ℝ} {H : Point n → Sym n}

/-- Restrict the equation to any open subset. -/
theorem restrict_lp_solution (hu : lp_solution p F U u f) (hV : IsOpen V) (h : V ⊆ U) :
    lp_solution p F V u f := by
  refine ⟨hu.1,hV,hu.2.2.1.mono h,?_⟩
  intro W hW hWV
  exact hu.2.2.2 W hW (hWV.trans h)

/-- Ordinary homogeneous solutions restrict by locality of both types of contacts. -/
theorem restrict_homogeneous (hu : homogeneous_solution F U u)
    (hV : IsOpen V) (h : V ⊆ U) : homogeneous_solution F V u := by
  refine ⟨hV,hu.2.1.mono h,?_⟩
  intro x hx v hv K hK
  obtain ⟨hq,hr⟩ := hu.2.2 x (h hx) v hv K hK
  exact ⟨fun hmax => hq ((hmax.isLocalMax (hV.mem_nhds hx)).isLocalMaxOn U),
    fun hmin => hr ((hmin.isLocalMin (hV.mem_nhds hx)).isLocalMinOn U)⟩

private theorem lp_solution_congr (hu : lp_solution p F U u f)
    (he : f =ᵐ[volume.restrict U] g) : lp_solution p F U u g := by
  refine ⟨hu.1,hu.2.1,hu.2.2.1,?_⟩
  intro W hW hWU v K hv ε hε
  have hfg : f =ᵐ[volume.restrict W] g := ae_restrict_of_ae_restrict_of_subset hWU he
  obtain ⟨hmax,hmin⟩ := hu.2.2.2 W hW hWU v K hv ε hε
  constructor
  · intro hle
    apply hmax
    filter_upwards [hfg,hle] with x hx h
    rwa [hx]
  · intro hge
    apply hmin
    filter_upwards [hfg,hge] with x hx h
    rwa [hx]

/-- The equation depends on the a.e. class of the datum on U. -/
theorem V3_ae_invariance :
    ∀ (n : ℕ) (p : ℝ) (F : Sym n → ℝ) (U : Set (Point n))
      (u f g : Point n → ℝ), f =ᵐ[volume.restrict U] g →
      (lp_solution p F U u f ↔ lp_solution p F U u g) := by
  intro n p F U u f g he
  exact ⟨fun h => lp_solution_congr h he, fun h => lp_solution_congr h he.symm⟩

/-- Lower the local exponent one compact set at a time, even on an unbounded domain. -/
theorem local_lp_mono (hf : local_lp p U f) (hq : 0 < q) (hqp : q ≤ p) :
    local_lp q U f := by
  refine ⟨hq,hf.2.1,?_⟩
  intro K hc hKU
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hc.measure_lt_top.ne
  exact (hf.2.2 K hc hKU).mono_exponent (ENNReal.ofReal_le_ofReal hqp)

/-- Keep the same weak derivatives and Hessian at the smaller exponent. -/
theorem sobolev_test_mono (hv : sobolev_test p U u H) (hq : 0 < q) (hqp : q ≤ p) :
    sobolev_test q U u H := by
  obtain ⟨_,ho,hc,hf,d,hd⟩ := hv
  refine ⟨hq,ho,hc,local_lp_mono hf hq hqp,d,?_⟩
  intro i
  obtain ⟨hi,hw,hij⟩ := hd i
  exact ⟨local_lp_mono hi hq hqp,hw,
    fun j => ⟨local_lp_mono (hij j).1 hq hqp,(hij j).2⟩⟩

/-- Transfer a solution at a lower exponent to the smaller class of tests. -/
theorem lp_solution_mono (hu : lp_solution q F U u f) (hqp : q ≤ p) :
    lp_solution p F U u f := by
  refine ⟨hu.1.trans_le hqp,hu.2.1,hu.2.2.1,?_⟩
  intro W hW hWU v K hv
  exact hu.2.2.2 W hW hWU v K (sobolev_test_mono hv hu.1 hqp)

/-- Local integrability passes to any smaller open test domain. -/
theorem restrict_local_lp (hf : local_lp p U f) (hV : IsOpen V) (h : V ⊆ U) :
    local_lp p V f :=
  ⟨hf.1,hV,fun K hK hKV => hf.2.2 K hK (hKV.trans h)⟩

/-- Both factors involving the smooth test vanish outside its support. -/
theorem restrict_weak_partial {i : Fin n} (hfg : weak_partial U f g i)
    (hV : IsOpen V) (h : V ⊆ U) : weak_partial V f g i := by
  obtain ⟨hU,hf,hg,he⟩ := hfg
  refine ⟨hV,hf.mono_set h,hg.mono_set h,?_⟩
  intro ψ hd hc hs
  have hp := he ψ hd hc (hs.trans h)
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet h
        (f := fun x => f x * fderiv ℝ ψ x (EuclideanSpace.single i 1)) (by
          intro x hx
          rw [fderiv_of_notMem_tsupport ℝ (mt (@hs x) hx.2), zero_apply, mul_zero]),
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet h
        (f := fun x => g x * ψ x) (by
          intro x hx
          rw [image_eq_zero_of_notMem_tsupport (mt (@hs x) hx.2), mul_zero])] at hp
  exact hp

/-- The same representative and symmetric field work on every smaller open set. -/
theorem restrict_sobolev_test (hv : sobolev_test p U u H) (hV : IsOpen V) (h : V ⊆ U) :
    sobolev_test p V u H := by
  obtain ⟨hp,_,hc,hf,d,hd⟩ := hv
  refine ⟨hp,hV,hc.mono h,restrict_local_lp hf hV h,d,?_⟩
  intro i
  obtain ⟨hi,hw,hij⟩ := hd i
  exact ⟨restrict_local_lp hi hV h, restrict_weak_partial hw hV h,
    fun j => ⟨restrict_local_lp (hij j).1 hV h,restrict_weak_partial (hij j).2 hV h⟩⟩

end EndpointFN.Foundation

end
