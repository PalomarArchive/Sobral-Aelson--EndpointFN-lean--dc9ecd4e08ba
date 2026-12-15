module

public import EndpointFN.Foundation.PerronRhsBasic
public import EndpointFN.Frozen.Pucci
public import EndpointFN.Frozen.WeakPartial
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import EndpointFN.Foundation.DirichletRhs
import EndpointFN.Foundation.OrdinaryABPRhs
import EndpointFN.Foundation.PucciFamily
import EndpointFN.Foundation.Quadratic
import EndpointFN.Foundation.RhsOrder
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Ring

/-! # Initial Dirichlet solution for the strong Pucci barrier

The zero boundary solution on the large ball is bounded by the global
source norm. Using that norm to set the initial height keeps it positive
even for a nonzero source supported outside the ball. For identically zero
data the zero function supplies all the required weak derivatives directly.
-/

public section

open Set Metric MeasureTheory

namespace EndpointFN.Foundation

variable {n : ℕ} {l L : ℝ}

/-- Obtain a nonnegative solution on the radius 4096 ball and a positive
initial height at least twice the size of the solution. -/
theorem exists_large_ball_pucci_solution (hn : 2 ≤ n) (hl : 0 < l) (hlL : l ≤ L) :
    ∃ K : ℝ, 0 < K ∧ ∀ f : Point n → ℝ, Continuous f → HasCompactSupport f →
      (∀ y, 0 ≤ f y) → f ≠ 0 →
      ∃ (v : Point n → ℝ) (M : ℝ), 0 < M ∧ M ≤ K * (eLpNorm f n volume).toReal ∧
        ContinuousOn v (closedBall 0 4096) ∧
        (∀ z ∈ closedBall 0 4096, 0 ≤ v z ∧ v z ≤ M / 2) ∧
        ordinary_subsolution_rhs (pucci L l) (ball 0 4096) v (-f) ∧
        ordinary_supersolution_rhs (pucci L l) (ball 0 4096) v (-f) := by
  obtain ⟨K, hK, habp⟩ := exists_ordinary_abp_rhs hn hl hlL
  have hR : (0 : ℝ) < 4096 := by norm_num
  have hn' : 0 < n := by omega
  have hF := in_family_pucci_max (n := n) hl hlL
  refine ⟨2 * (K * 4096), by positivity, ?_⟩
  intro f hc hk hf hne
  have hmem : MemLp f n volume := hc.memLp_of_hasCompactSupport hk
  have hpos : 0 < (eLpNorm f n volume).toReal := by
    refine ENNReal.toReal_pos (fun he => hne ?_) hmem.eLpNorm_ne_top
    exact Measure.eq_of_ae_eq ((eLpNorm_eq_zero_iff (by exact_mod_cast hn'.ne')).mp he)
      hc continuous_zero
  obtain ⟨v, hvc, hv, hv', hvb, _⟩ := exists_ordinary_dirichlet_rhs hn' hl hF hR
    (x := 0) (g := -f) hc.neg.continuousOn (φ := fun _ => 0) continuousOn_const
  refine ⟨v, _, mul_pos (by positivity) hpos, le_rfl, hvc, ?_, hv, hv'⟩
  have hzero : ordinary_subsolution_rhs (pucci L l) (ball (0 : Point n) 4096)
      (fun _ => 0) (fun _ => 0) := by
    apply ordinary_subsolution_rhs_of_has_hessian hF.1 hl.le isOpen_ball
    intro y _
    refine ⟨0, ?_, hF.2.ge⟩
    simpa only [mul_zero, zero_smul, zero_mul] using has_hessian_quadratic 0 y
  have hcl := closure_ball (0 : Point n) hR.ne'
  have hcompact : IsCompact (closure (ball (0 : Point n) 4096)) := by
    rw [hcl]
    exact isCompact_closedBall _ _
  have hle := ordinary_rhs_comparison hn' hl hlL hF.1 hcompact hzero hv' continuousOn_const
    hc.neg.continuousOn continuousOn_const (by rwa [hcl] : ContinuousOn v (closure (ball 0 4096)))
    (fun y _ => neg_nonpos.mpr (hf y)) (fun _ hy => (hvb hy).ge)
  rw [hcl] at hle
  intro z hz
  refine ⟨hle z hz, ?_⟩
  have h := habp _ hF 0 _ 0 v (-f) hR hc.neg.continuousOn hvc hv
    (fun y hy => (hvb (by rwa [frontier_ball _ hR.ne'])).le) z hz
  have he : (fun y => max (-(-f) y) 0) = f := by
    funext y
    rw [Pi.neg_apply, neg_neg, max_eq_left (hf y)]
  rw [zero_add, he, ENNReal.ofReal_natCast] at h
  exact h.trans ((mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono hmem.eLpNorm_ne_top (eLpNorm_mono_measure f Measure.restrict_le_self))
    (mul_pos hK hR).le).trans_eq (by ring))

/-- The zero source has a strong barrier at every allowed exponent and constant. -/
theorem strong_barrier_zero {p K : ℝ} (_hp : 1 ≤ p) (_hK : 0 < K) :
    ∃ (v : Point n → ℝ) (d : Fin n → Point n → ℝ) (H : Point n → Sym n),
      ContinuousOn v (closedBall 0 1) ∧
      (∀ x ∈ closedBall 0 1,
        0 ≤ v x ∧ v x ≤ K * (eLpNorm (0 : Point n → ℝ) n volume).toReal) ∧
      (∀ i, weak_partial (ball 0 1) v (d i) i) ∧
      (∀ i j, weak_partial (ball 0 1) (d i) (fun x => (H x).val i j) j) ∧
      (∀ i, eLpNorm (d i) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤
        ENNReal.ofReal K * (eLpNorm (0 : Point n → ℝ) (ENNReal.ofReal p) volume +
          eLpNorm (0 : Point n → ℝ) n volume)) ∧
      (∀ i j, eLpNorm (fun x => (H x).val i j) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1)) ≤
        ENNReal.ofReal K * (eLpNorm (0 : Point n → ℝ) (ENNReal.ofReal p) volume +
          eLpNorm (0 : Point n → ℝ) n volume)) ∧
      (∀ᵐ x ∂volume.restrict (ball 0 1), pucci L l (H x) ≤ -(0 : Point n → ℝ) x) := by
  have hw (i : Fin n) : weak_partial (ball 0 1) 0 0 i := by
    refine ⟨isOpen_ball, locallyIntegrableOn_zero, locallyIntegrableOn_zero, ?_⟩
    intro ψ _ _ _
    simp
  refine ⟨0, 0, 0, continuousOn_const, by simp, hw, fun _ j => hw j,
    by simp, ?_, ?_⟩
  · intro i j
    change eLpNorm (0 : Point n → ℝ) _ _ ≤ _
    simp
  · exact ae_of_all _ fun _ => (pucci_zero L l).trans_le (by simp)

end EndpointFN.Foundation

end
