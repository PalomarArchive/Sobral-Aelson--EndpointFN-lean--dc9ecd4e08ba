module

public import EndpointFN.Foundation.PerronRhsBasic
public import Mathlib.Topology.Algebra.Support
import EndpointFN.Foundation.DirichletRhs
import EndpointFN.Foundation.PucciFamily
import EndpointFN.Foundation.Quadratic
import EndpointFN.Foundation.RhsOrder
import EndpointFN.Foundation.SourceAverages
import EndpointFN.Foundation.SourceDecay
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Nonnegative majorants for bounded sources

A continuous nonnegative source with height h and support volume at most
the volume of a radius s ball has normalized n-norm at most h times s.
Apply the source estimates to a zero-boundary Dirichlet solution. Comparison
with zero gives the sign needed to use this solution on smaller balls.
-/

public section

open Set Metric MeasureTheory

namespace EndpointFN.Foundation

variable {n : ℕ} {l L s H : ℝ} {f : Point n → ℝ}

/-- Bound an integral using the height and the volume of the topological support. -/
theorem source_integral_le_of_height (hn : 0 < n) (hc : Continuous f)
    (hk : HasCompactSupport f) (hf : ∀ y, 0 ≤ f y) (hH : ∀ y, f y ≤ H)
    (hvol : volume.real (tsupport f) ≤ s ^ n * volume.real (ball (0 : Point n) 1)) :
    (∫ y, f y ^ n) ≤ (H * s) ^ n * volume.real (ball (0 : Point n) 1) := by
  have hp : Integrable (fun y => f y ^ n) :=
    (hc.pow n).integrable_of_hasCompactSupport
      (hk.comp_left (g := fun a => a ^ n) (zero_pow hn.ne'))
  have hi : Integrable ((tsupport f).indicator (fun _ => H ^ n)) (volume : Measure (Point n)) :=
    (integrableOn_const hk.isCompact.measure_lt_top.ne).integrable_indicator
      (isClosed_tsupport f).measurableSet
  have hle (y) : f y ^ n ≤ (tsupport f).indicator (fun _ => H ^ n) y := by
    by_cases hy : y ∈ tsupport f
    · rw [indicator_of_mem hy]
      exact pow_le_pow_left₀ (hf y) (hH y) n
    · have hz : f y = 0 := not_ne_iff.mp fun h => hy (subset_tsupport f h)
      rw [indicator_of_notMem hy, hz, zero_pow hn.ne']
  refine (integral_mono hp hi hle).trans ?_
  rw [integral_indicator (isClosed_tsupport _).measurableSet, setIntegral_const, smul_eq_mul,
    mul_pow, mul_assoc, mul_comm _ (H ^ n)]
  exact mul_le_mul_of_nonneg_left hvol (pow_nonneg ((hf 0).trans (hH 0)) n)

/-- A uniform bound for subsolutions with zero boundary values bounds a
nonnegative supersolution for the same negative right-hand side. -/
theorem exists_pucci_majorant_of_abp (hn : 0 < n) (hl : 0 < l) (hlL : l ≤ L)
    {x : Point n} {R M : ℝ} (hR : 0 < R) (hc : Continuous f) (hf : ∀ y, 0 ≤ f y)
    (habp : ∀ u : Point n → ℝ, ContinuousOn u (closedBall x R) →
      ordinary_subsolution_rhs (pucci L l) (ball x R) u (-f) →
      (∀ y ∈ frontier (ball x R), u y ≤ 0) → ∀ y ∈ closedBall x R, u y ≤ M) :
    ∃ v : Point n → ℝ, ContinuousOn v (closedBall x R) ∧
      ordinary_supersolution_rhs (pucci L l) (ball x R) v (-f) ∧
      ∀ y ∈ closedBall x R, 0 ≤ v y ∧ v y ≤ M := by
  have hF := in_family_pucci_max (n := n) hl hlL
  obtain ⟨v, hvc, hv, hv', hvb, _⟩ := exists_ordinary_dirichlet_rhs hn hl hF hR
    (x := x) (g := -f) hc.neg.continuousOn (φ := fun _ => 0) continuousOn_const
  have hzero : ordinary_subsolution_rhs (pucci L l) (ball x R)
      (fun _ => 0) (fun _ => 0) := by
    apply ordinary_subsolution_rhs_of_has_hessian hF.1 hl.le isOpen_ball
    intro y _
    refine ⟨0, ?_, hF.2.ge⟩
    simpa only [mul_zero, zero_smul, zero_mul] using has_hessian_quadratic 0 y
  have hcl := closure_ball x hR.ne'
  have hk : IsCompact (closure (ball x R)) := by rw [hcl]; exact isCompact_closedBall _ _
  have hle := ordinary_rhs_comparison hn hl hlL hF.1 hk hzero hv' continuousOn_const
    hc.neg.continuousOn continuousOn_const (by rwa [hcl] : ContinuousOn v (closure (ball x R)))
    (fun y _ => neg_nonpos.mpr (hf y)) (fun _ hy => (hvb hy).ge)
  rw [hcl] at hle
  exact ⟨v, hvc, hv', fun y hy => ⟨hle y hy, habp v hvc hv (fun _ h => (hvb h).le) y hy⟩⟩

/-- The lowest layer has no smallness constraint on its support volume. -/
theorem exists_pucci_bounded_majorant (hn : 2 ≤ n) (hl : 0 < l) (hlL : l ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Point n) (r t : ℝ) (f : Point n → ℝ),
      0 < r → 0 < t → Continuous f → (∀ y, 0 ≤ f y) → (∀ y, f y ≤ t) →
      tsupport f ⊆ closedBall x (2 * r) →
      ∃ v : Point n → ℝ, ContinuousOn v (closedBall x (4 * r)) ∧
        ordinary_supersolution_rhs (pucci L l) (ball x (4 * r)) v (-f) ∧
        ∀ y ∈ closedBall x (4 * r), 0 ≤ v y ∧ v y ≤ C * r ^ 2 * t := by
  obtain ⟨K, hK, habp⟩ := exists_pucci_abp_of_source_integral hn hl hlL
  refine ⟨4 * K, by positivity, ?_⟩
  intro x r t f hr ht hc hf hupper hs
  have hR : 0 < 4 * r := by positivity
  have hk : HasCompactSupport f :=
    (isCompact_closedBall x _).of_isClosed_subset (isClosed_tsupport f) hs
  have hsub : tsupport f ⊆ ball x (4 * r) :=
    hs.trans (closedBall_subset_ball (by linarith only [hr]))
  have hvol := (measureReal_mono hsub (measure_ball_lt_top (μ := volume)).ne).trans_eq
    (real_volume_ball x hR)
  have hi := source_integral_le_of_height (by omega : 0 < n) hc hk hf hupper hvol
  apply exists_pucci_majorant_of_abp (by omega) hl hlL hR hc hf
  intro u huc hu hb y hy
  exact (habp x r (t * (4 * r)) f u hr (mul_pos ht hR) hc hf hk hi huc hu hb y hy).trans_eq
    (by ring)

/-- An additional factor 2⁻ᵏ comes from the small support volume. -/
theorem exists_pucci_small_support_majorant (hn : 2 ≤ n) (hl : 0 < l) (hlL : l ≤ L) :
    ∃ D : ℝ, 2 ≤ D ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (k : ℕ) (x : Point n) (r H : ℝ) (f : Point n → ℝ),
      0 < r → 0 < H → Continuous f → (∀ y, 0 ≤ f y) → (∀ y, f y ≤ H) →
      tsupport f ⊆ closedBall x (2 * r) →
      volume.real (tsupport f) ≤ (r / D ^ k) ^ n * volume.real (ball (0 : Point n) 1) →
      ∃ v : Point n → ℝ, ContinuousOn v (closedBall x (4 * r)) ∧
        ordinary_supersolution_rhs (pucci L l) (ball x (4 * r)) v (-f) ∧
        ∀ y ∈ closedBall x (4 * r),
          0 ≤ v y ∧ v y ≤ C * r * (H * (r / D ^ k) / 2 ^ k) := by
  obtain ⟨D, hD, C, hC, habp⟩ := exists_iterated_source_bound hn hl hlL
  have hD' : 0 < D := by linarith only [hD]
  refine ⟨D, hD, C, hC, ?_⟩
  intro k x r H f hr hH hc hf hupper hs hvol
  have hk : HasCompactSupport f :=
    (isCompact_closedBall x _).of_isClosed_subset (isClosed_tsupport f) hs
  have hi := source_integral_le_of_height (by omega : 0 < n) hc hk hf hupper hvol
  apply exists_pucci_majorant_of_abp (by omega) hl hlL (by positivity) hc hf
  intro u
  exact habp k x r _ f u hr (by positivity) hc hf hs hvol hi

end EndpointFN.Foundation

end
