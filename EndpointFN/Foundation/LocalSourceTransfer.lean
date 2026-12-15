module

public import EndpointFN.Foundation.PerronRhsBasic
public import EndpointFN.Frozen.InFamily
import EndpointFN.Foundation.ClassicalContact
import EndpointFN.Foundation.DirichletRhs
import EndpointFN.Foundation.OrdinaryABPRhs
import EndpointFN.Foundation.PerronTest
import EndpointFN.Foundation.PerronTranslation
import EndpointFN.Foundation.PucciFamily
import EndpointFN.Foundation.Quadratic
import EndpointFN.Foundation.SmoothABP
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Local transfer of a nonnegative source

Solve with zero boundary values on the larger ball. The ABP bound allows
a quadratic shift that makes the result nonpositive throughout the support
of the source and nonnegative on the larger sphere. Take the minimum with
zero and extend by zero. Outside the source support a lower test touching
the zero branch already satisfies the desired inequality.
-/

public section

open Set Metric MeasureTheory
open scoped ENNReal

namespace EndpointFN.Foundation

variable {n : ℕ} {l L a : ℝ} {F : Sym n → ℝ} {U V : Set (Point n)}
  {v g f : Point n → ℝ}

/-- A positive quadratic increases the supersolution source by at most the
upper ellipticity coefficient times the trace of its Hessian. -/
theorem ordinary_supersolution_rhs_add_centered_quadratic (hF : elliptic l L F)
    (hv : ordinary_supersolution_rhs F V v g) (x : Point n) (d : ℝ) (ha : 0 ≤ a)
    (hbound : ∀ y ∈ V, g y + L * (2 * a * n) ≤ f y) :
    ordinary_supersolution_rhs F V (fun y => v y + (a * ‖y - x‖ ^ 2 + d)) f := by
  let ψ := fun y : Point n => a * ‖y - x‖ ^ 2 + d
  have hψ : ContDiff ℝ 2 ψ :=
    (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)).add contDiff_const
  have hJ (y) : has_hessian ψ y ((2 * a) • (1 : Sym n)) := by
    apply has_hessian_add_const
    simpa only [sub_add_cancel] using has_hessian_translate (has_hessian_quadratic a (y - x)) x
  refine ⟨hv.1, hv.2.1.add hψ.continuous.continuousOn, ?_⟩
  intro y hy w hw H hH hm
  have he : v - (w - ψ) = (fun z => v z + ψ z) - w := by
    funext z
    simp only [Pi.sub_apply]
    ring
  have htest := hv.2.2 y hy (w - ψ) (hw.sub hψ.contDiffAt) _ (has_hessian_sub hH (hJ y))
  rw [he] at htest
  have hs := elliptic_add_identity_le hF (H - (2 * a) • (1 : Sym n))
    (show 0 ≤ 2 * a by positivity)
  rw [sub_add_cancel] at hs
  linarith only [htest hm, hs, hbound y hy]

/-- Paste a local supersolution with the zero function by a minimum.
Where the target source is negative the local branch must be available
and no larger than zero. -/
theorem exists_supersolution_min_zero (hl : 0 ≤ l) (hF : in_family l L F)
    (hU : IsOpen U) (hVU : V ⊆ U) (hv : ordinary_supersolution_rhs F V v g)
    (hc : ContinuousOn v (closure V)) (hb : ∀ y ∈ frontier V, 0 ≤ v y)
    (hs : ∀ y ∈ U, g y < 0 → y ∈ V ∧ v y ≤ 0) :
    ∃ m : Point n → ℝ, Continuous m ∧ (∀ y, m y ≤ 0) ∧
      (∀ y ∉ V, m y = 0) ∧ ordinary_supersolution_rhs F U m g := by
  classical
  let m := V.piecewise (fun y => min (v y) 0) (fun _ => 0)
  have hcont : Continuous m := continuous_piecewise (fun y hy => min_eq_right (hb y hy))
    (hc.inf continuousOn_const) continuousOn_const
  have hout (y) (hy : y ∉ V) : m y = 0 := piecewise_eq_of_notMem _ _ _ hy
  have hin (y) (hy : y ∈ V) : m y = min (v y) 0 := piecewise_eq_of_mem _ _ _ hy
  have hnonpos (y) : m y ≤ 0 := by
    by_cases hy : y ∈ V
    · rw [hin y hy]
      exact min_le_right _ _
    · exact (hout y hy).le
  refine ⟨m, hcont, hnonpos, hout, hU, hcont.continuousOn, ?_⟩
  intro y hy w hw H hH hm
  by_cases hactive : y ∈ V ∧ v y ≤ 0
  · apply hv.2.2 y hactive.1 w hw H hH
    filter_upwards [self_mem_nhdsWithin, hm.mono hVU] with z hz hmin
    change m y - w y ≤ m z - w z at hmin
    rw [hin y hactive.1, min_eq_left hactive.2, hin z hz] at hmin
    exact hmin.trans (sub_le_sub (min_le_left _ _) le_rfl)
  have hg : 0 ≤ g y := le_of_not_gt (mt (hs y hy) hactive)
  have he : m y = 0 := by
    by_cases hyV : y ∈ V
    · rw [hin y hyV, min_eq_right (le_of_not_ge (fun h => hactive ⟨hyV, h⟩))]
    · exact hout y hyV
  have hzero : has_hessian (fun _ : Point n => (0 : ℝ)) y 0 := by
    simpa only [mul_zero, zero_smul, zero_mul] using has_hessian_quadratic 0 y
  have htest : IsLocalMin ((fun _ : Point n => (0 : ℝ)) - w) y := by
    filter_upwards [hm.isLocalMin (hU.mem_nhds hy)] with z hz
    change m y - w y ≤ m z - w z at hz
    rw [he] at hz
    exact hz.trans (sub_le_sub (hnonpos z) le_rfl)
  exact ((elliptic_contact hF.1 hl hzero hH).2 htest).trans (hF.2.trans_le hg)

/-- A fixed multiple of t on a ball of radius 10r absorbs a source supported
in the concentric closed ball of radius 4r with unnormalized n-norm at most tr.
The correcting supersolution vanishes off the larger open ball. -/
theorem exists_local_source_transfer (hn : 2 ≤ n) (hl : 0 < l) (hlL : l ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (Point n)) (x : Point n) (r t : ℝ) (f χ : Point n → ℝ),
      IsOpen U → 0 < r → 0 < t → closedBall x (10 * r) ⊆ U →
      ContinuousOn f (closure U) → (∀ y ∈ closure U, 0 ≤ f y) →
      (∀ y ∈ closure U, y ∉ closedBall x (4 * r) → f y = 0) →
      (eLpNorm f (ENNReal.ofReal (n : ℝ)) (volume.restrict (ball x (10 * r)))).toReal ≤ t * r →
      ContinuousOn χ (closure U) → (∀ y ∈ closure U, 0 ≤ χ y) →
      (∀ y ∈ closedBall x (10 * r), χ y = 1) →
      ∃ m : Point n → ℝ, ContinuousOn m (closure U) ∧ (∀ y, m y ≤ 0) ∧
        (∀ y ∉ ball x (10 * r), m y = 0) ∧
        ordinary_supersolution_rhs (pucci L l) U m (fun y => -f y + C * t * χ y) := by
  obtain ⟨K, hK, habp⟩ := exists_ordinary_abp_rhs hn hl hlL
  have hL := hl.trans_le hlL
  let C := L * (2 * K * n)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, ?_⟩
  intro U x r t f χ hU hr ht hsub hf hfpos hsupp hnorm _hχ hχpos hχone
  have hF := in_family_pucci_max (n := n) hl hlL
  have hR : 0 < 10 * r := by positivity
  have hKsub := hsub.trans subset_closure
  have hf' : ContinuousOn (fun y => -f y) (closedBall x (10 * r)) := (hf.mono hKsub).neg
  obtain ⟨v, hc, hv, hv', he, _⟩ := exists_ordinary_dirichlet_rhs (by omega : 0 < n)
    hl hF hR hf' (φ := fun _ => 0) continuousOn_const
  have hb (y) (hy : y ∈ sphere x (10 * r)) : v y = 0 := he (by rwa [frontier_ball _ hR.ne'])
  have hnormeq : (fun y => max (- -f y) 0) =ᵐ[volume.restrict (ball x (10 * r))] f := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    exact (congrArg (fun a : ℝ => max a 0) (neg_neg (f y))).trans
      (max_eq_left (hfpos y (hKsub (ball_subset_closedBall hy))))
  let a := K * t
  have ha : 0 < a := mul_pos hK ht
  have hupper (y) (hy : y ∈ closedBall x (10 * r)) : v y ≤ 10 * a * r ^ 2 := by
    have h := habp _ hF x _ 0 v _ hR hf' hc hv (fun z hz => (hb z hz).le) y hy
    rw [zero_add, eLpNorm_congr_ae hnormeq] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hnorm (by positivity : 0 ≤ K * (10 * r))).trans_eq
      (by unfold a; ring))
  let w := fun y => v y + (a * ‖y - x‖ ^ 2 + -(36 * a * r ^ 2))
  let g := fun y => -f y + C * t * χ y
  have hw : ordinary_supersolution_rhs (pucci L l) (ball x (10 * r)) w g := by
    apply ordinary_supersolution_rhs_add_centered_quadratic hF.1 hv' x _ ha.le
    intro y hy
    unfold g C a
    rw [hχone y (ball_subset_closedBall hy)]
    exact le_of_eq (by ring)
  have hwc : ContinuousOn w (closure (ball x (10 * r))) := by
    rw [closure_ball _ hR.ne']
    unfold w
    exact hc.add (by fun_prop)
  have hwb (y) (hy : y ∈ frontier (ball x (10 * r))) : 0 ≤ w y := by
    rw [frontier_ball _ hR.ne'] at hy
    unfold w
    rw [hb y hy, ← dist_eq_norm, mem_sphere.mp hy]
    linarith only [mul_nonneg ha.le (sq_nonneg r)]
  have hactive (y) (hy : y ∈ U) (hneg : g y < 0) : y ∈ ball x (10 * r) ∧ w y ≤ 0 := by
    have hy4 : y ∈ closedBall x (4 * r) := by
      by_contra h
      unfold g at hneg
      rw [hsupp y (subset_closure hy) h, neg_zero, zero_add] at hneg
      exact hneg.not_ge (mul_nonneg (mul_pos hC ht).le (hχpos y (subset_closure hy)))
    have hy10 : y ∈ ball x (10 * r) :=
      closedBall_subset_ball (by linarith only [hr] : 4 * r < 10 * r) hy4
    refine ⟨hy10, ?_⟩
    have hd : ‖y - x‖ ≤ 4 * r := by rwa [← dist_eq_norm, ← mem_closedBall]
    have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd 2) ha.le
    unfold w
    linarith only [hsq, hupper y (ball_subset_closedBall hy10), mul_nonneg ha.le (sq_nonneg r)]
  obtain ⟨m, hmc, hm, hzero, hm'⟩ := exists_supersolution_min_zero hl.le hF hU
    (ball_subset_closedBall.trans hsub) hw hwc hwb hactive
  exact ⟨m, hmc.continuousOn, hm, hzero, hm'⟩

end EndpointFN.Foundation

end
