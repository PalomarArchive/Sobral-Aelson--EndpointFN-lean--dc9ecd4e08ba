module

public import EndpointFN.Frozen.InFamily
public import EndpointFN.Frozen.LpSolution
public import EndpointFN.Foundation.PerronBasic
import EndpointFN.Foundation.PerronTest
import EndpointFN.Foundation.SmoothABP
import EndpointFN.Foundation.Pucci
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Both signs of the smooth ABP reduction

The dual operator is X ↦ −F(−X). The same upper estimate is used once for u
and once for −u. The smooth ABP estimate is an explicit mathematical prerequisite
of this internal reduction for the zero-datum equation.
-/

public section

open Set Metric MeasureTheory
open scoped ContDiff

namespace EndpointFN.Foundation

variable {n : ℕ} {p l L : ℝ} {U : Set (Point n)} {F : Sym n → ℝ}
  {u v : Point n → ℝ} {H : Point n → Sym n}

/-- Negation changes the signs of both representatives in the weak identity. -/
theorem weak_partial_neg {i : Fin n} (hv : weak_partial U u v i) :
    weak_partial U (-u) (-v) i := by
  refine ⟨hv.1, hv.2.1.neg, hv.2.2.1.neg, ?_⟩
  intro ψ hψ hc hs
  simp only [Pi.neg_apply, neg_mul, integral_neg, hv.2.2.2 ψ hψ hc hs]

private theorem local_lp_neg (hv : local_lp p U v) : local_lp p U (-v) :=
  ⟨hv.1, hv.2.1, fun K hc hs => (hv.2.2 K hc hs).neg⟩

/-- The negative of a Sobolev test has the negative weak Hessian. -/
theorem sobolev_test_neg (hv : sobolev_test p U v H) : sobolev_test p U (-v) (-H) := by
  obtain ⟨hp, hU, hc, hlp, d, hd⟩ := hv
  refine ⟨hp, hU, hc.neg, local_lp_neg hlp, fun i => -(d i), ?_⟩
  intro i
  obtain ⟨hi, hw, hij⟩ := hd i
  exact ⟨local_lp_neg hi, weak_partial_neg hw,
    fun j => ⟨local_lp_neg (hij j).1, weak_partial_neg (hij j).2⟩⟩

/-- The lower contacts of u are upper contacts of its negative for the dual operator. -/
theorem ordinary_subsolution_neg_of_homogeneous (hu : homogeneous_solution F U u) :
    ordinary_subsolution (fun X => -F (-X)) U (-u) := by
  refine ⟨hu.1, hu.2.1.neg, ?_⟩
  intro x hx v hv J hJ hm
  have hneg : has_hessian (-v) x (-J) := by
    change has_hessian (fun y => -v y) x (-J)
    simpa only [neg_one_mul, neg_one_smul] using has_hessian_const_mul hJ (-1)
  have he : (fun y => -((-u - v) y)) = u - -v := by
    funext y
    simp only [Pi.sub_apply, Pi.neg_apply, neg_sub, sub_neg_eq_add, add_comm]
  apply neg_nonneg.mpr
  apply (hu.2.2 x hx (-v) hv.neg (-J) hneg).2
  rw [← he]
  exact hm.neg

/-- At p = n this reduces the zero-datum implication to the upper smooth
ABP bound on interior balls, with a constant fixed before the smooth test is chosen. -/
theorem lp_solution_zero_of_smooth_abp (hp : 1 ≤ p) (hF : in_family l L F)
    (hl : 0 ≤ l) (hL : 0 ≤ L) (hu : homogeneous_solution F U u)
    (habp : ∀ (G : Sym n → ℝ) (z : Point n → ℝ),
      in_family l L G → ordinary_subsolution G U z →
      ∀ (x : Point n) (r : ℝ), 0 < r → closedBall x r ⊆ U →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : Point n → ℝ) (W : Point n → Sym n),
        ContDiff ℝ ∞ w → Continuous W → (∀ y, has_hessian w y (W y)) →
        ∀ b : ℝ, (∀ y ∈ sphere x r, z y - w y ≤ b) →
          z x - w x ≤ b + C * (eLpNorm (fun y => max (G (W y)) 0)
            (ENNReal.ofReal p) (volume.restrict (ball x r))).toReal) :
    lp_solution p F U u 0 := by
  have hsub : ordinary_subsolution F U u :=
    ⟨hu.1, hu.2.1, fun x hx v hv J hJ => (hu.2.2 x hx v hv J hJ).1⟩
  refine ⟨zero_lt_one.trans_le hp, hu.1, hu.2.1, ?_⟩
  intro V _ hVU v H hv ε hε
  constructor
  · intro hb x hx
    exact not_isLocalMaxOn_of_smooth_abp hp hF.1 hl hL (habp F u hF hsub) hVU hv hε
      (by simpa only [Pi.zero_apply, zero_sub] using hb) hx
  · intro hb x hx hm
    have hD := in_family_neg hF
    have hdual := habp _ _ hD (ordinary_subsolution_neg_of_homogeneous hu)
    apply not_isLocalMaxOn_of_smooth_abp hp hD.1 hl hL hdual hVU (sobolev_test_neg hv) hε _ hx
    · have he : -u - -v = (fun y => -((u - v) y)) := by
        funext y
        simp only [Pi.sub_apply, Pi.neg_apply, neg_sub_neg, neg_sub]
      rw [he]
      exact hm.neg
    · filter_upwards [hb] with y hy
      simp only [Pi.zero_apply, zero_add] at hy
      simpa only [Pi.neg_apply, neg_neg] using neg_le_neg hy

end EndpointFN.Foundation

end
