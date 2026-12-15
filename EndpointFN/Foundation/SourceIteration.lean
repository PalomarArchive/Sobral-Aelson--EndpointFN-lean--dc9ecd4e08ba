module

public import EndpointFN.Foundation.PerronRhsBasic
public import Mathlib.Topology.Algebra.Support
import EndpointFN.Foundation.DirichletRhs
import EndpointFN.Foundation.OrdinaryABPRhs
import EndpointFN.Foundation.PucciFamily
import EndpointFN.Foundation.SourceAverages
import EndpointFN.Foundation.TransferAverage
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Iterating a source contraction on one fixed ball

At stage k the support radius is strictly less than 2r + 2r/Dᵏ. This gives
room for each transfer inside the open ball of radius 4r even when D = 2.
The comparison uses a zero-boundary Dirichlet solution for the next source.
Only the last source needs the ordinary ABP estimate.
-/

public section

open Set Metric MeasureTheory

namespace EndpointFN.Foundation

variable {n : ℕ} {l L D : ℝ}

/-- Convert the global integral bound to an ordinary ABP bound on the ball.
The volume of the unit ball is retained in the constant. -/
theorem exists_pucci_abp_of_source_integral (hn : 2 ≤ n) (hl : 0 < l) (hlL : l ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Point n) (r A : ℝ) (f u : Point n → ℝ),
      0 < r → 0 < A → Continuous f → (∀ y, 0 ≤ f y) → HasCompactSupport f →
      (∫ y, f y ^ n) ≤ A ^ n * volume.real (ball (0 : Point n) 1) →
      ContinuousOn u (closedBall x (4 * r)) →
      ordinary_subsolution_rhs (pucci L l) (ball x (4 * r)) u (-f) →
      (∀ y ∈ frontier (ball x (4 * r)), u y ≤ 0) →
      ∀ y ∈ closedBall x (4 * r), u y ≤ C * r * A := by
  have hn' : 0 < n := by omega
  obtain ⟨K, hK, habp⟩ := exists_ordinary_abp_rhs hn hl hlL
  let V := volume.real (ball (0 : Point n) 1)
  have hV : 0 < V := positive_real_volume_ball _ one_pos
  refine ⟨4 * K * (1 + V), by positivity, ?_⟩
  intro x r A f u hr hA hc hf hk hi huc hu hb y hy
  have hp : Integrable (fun y => f y ^ n) :=
    (hc.pow n).integrable_of_hasCompactSupport
      (hk.comp_left (g := fun a => a ^ n) (zero_pow hn'.ne'))
  have hnorm : (eLpNorm f n (volume.restrict (ball x (4 * r)))).toReal ≤ A * (1 + V) := by
    apply (pow_le_pow_iff_left₀ ENNReal.toReal_nonneg (by positivity) hn'.ne').mp
    rw [← integral_pow_of_nonneg hn' hc hf, mul_pow]
    have hV' : V ≤ (1 + V) ^ n :=
      (le_add_of_nonneg_left zero_le_one).trans
        (le_self_pow₀ (le_add_of_nonneg_right hV.le) hn'.ne')
    exact (setIntegral_le_integral hp (ae_of_all _ fun y => pow_nonneg (hf y) n)).trans
      (hi.trans (mul_le_mul_of_nonneg_left hV' (pow_pos hA n).le))
  have hR : 0 < 4 * r := by positivity
  rw [frontier_ball _ hR.ne'] at hb
  have h := habp _ (in_family_pucci_max hl hlL) x _ 0 u (-f) hR hc.neg.continuousOn
    huc hu hb y hy
  have he : (fun z => max (-(-f) z) 0) = f := by
    funext z
    rw [Pi.neg_apply, neg_neg, max_eq_left (hf z)]
  rw [zero_add, he, ENNReal.ofReal_natCast] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hnorm (mul_pos hK hR).le).trans_eq (by ring))

/-- A transfer from scale r/Dᵏ⁺¹ to r/Dᵏ keeps the enlarged support inside the
fixed open ball. The strict input controls the endpoint k = 0 and D = 2. -/
private theorem source_radius_step {r R : ℝ} (hr : 0 < r) (hD : 2 ≤ D) (k : ℕ)
    (hR : R < 2 * r + 2 * (r / D ^ (k + 1))) :
    D * (r / D ^ (k + 1)) = r / D ^ k ∧
      R + D * (r / D ^ (k + 1)) < 2 * r + 2 * (r / D ^ k) ∧
      R + D * (r / D ^ (k + 1)) < 4 * r := by
  have hD' : 0 < D := by linarith only [hD]
  have he : D * (r / D ^ (k + 1)) = r / D ^ k := by
    rw [pow_succ, ← div_div, mul_div_cancel₀ _ hD'.ne']
  have hstep : R + D * (r / D ^ (k + 1)) < 2 * r + 2 * (r / D ^ k) := by
    have hsmall := mul_le_mul_of_nonneg_right hD
      (show 0 ≤ r / D ^ (k + 1) by positivity)
    linarith only [hR, hsmall, he]
  have hsmall : r / D ^ k ≤ r := div_le_self hr.le (one_le_pow₀ (by linarith only [hD]))
  exact ⟨he, hstep, by linarith only [hstep, hsmall]⟩

/-- After k contractions the normalized n-norm bound A has decreased to
A/2ᵏ. The only one-step premise is the indicated source transfer. -/
theorem exists_iterated_source_bound_of_contraction
    (hn : 2 ≤ n) (hl : 0 < l) (hlL : l ≤ L) (hD : 2 ≤ D)
    (hstep : ∀ (U : Set (Point n)) (x : Point n) (R s A : ℝ) (f : Point n → ℝ),
      IsOpen U → closedBall x (R + D * s) ⊆ U → 0 < s → 0 < A →
      Continuous f → (∀ y, 0 ≤ f y) → tsupport f ⊆ closedBall x R →
      volume.real (tsupport f) ≤ s ^ n * volume.real (ball (0 : Point n) 1) →
      (∫ y, f y ^ n) ≤ A ^ n * volume.real (ball (0 : Point n) 1) →
      ∃ g m : Point n → ℝ, Continuous g ∧ (∀ y, 0 ≤ g y) ∧
        tsupport g ⊆ closedBall x (R + D * s) ∧
        volume.real (tsupport g) ≤ (D * s) ^ n * volume.real (ball (0 : Point n) 1) ∧
        (∫ y, g y ^ n) ≤ (A / 2) ^ n * volume.real (ball (0 : Point n) 1) ∧
        ContinuousOn m (closure U) ∧ (∀ y, m y ≤ 0) ∧ (∀ y ∈ frontier U, m y = 0) ∧
        ordinary_supersolution_rhs (pucci L l) U m (fun y => -f y + g y)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (x : Point n) (r A : ℝ) (f u : Point n → ℝ),
      0 < r → 0 < A → Continuous f → (∀ y, 0 ≤ f y) → tsupport f ⊆ closedBall x (2 * r) →
      volume.real (tsupport f) ≤ (r / D ^ k) ^ n * volume.real (ball (0 : Point n) 1) →
      (∫ y, f y ^ n) ≤ A ^ n * volume.real (ball (0 : Point n) 1) →
      ContinuousOn u (closedBall x (4 * r)) →
      ordinary_subsolution_rhs (pucci L l) (ball x (4 * r)) u (-f) →
      (∀ y ∈ frontier (ball x (4 * r)), u y ≤ 0) →
      ∀ y ∈ closedBall x (4 * r), u y ≤ C * r * (A / 2 ^ k) := by
  obtain ⟨C, hC, hbase⟩ := exists_pucci_abp_of_source_integral hn hl hlL
  have hD' : 0 < D := by linarith only [hD]
  have hiter (k : ℕ) (x : Point n) (r R A : ℝ) (f u : Point n → ℝ)
      (hr : 0 < r) (hR : R < 2 * r + 2 * (r / D ^ k)) (hA : 0 < A)
      (hc : Continuous f) (hf : ∀ y, 0 ≤ f y) (hsupp : tsupport f ⊆ closedBall x R)
      (hvol : volume.real (tsupport f) ≤ (r / D ^ k) ^ n * volume.real (ball (0 : Point n) 1))
      (hi : (∫ y, f y ^ n) ≤ A ^ n * volume.real (ball (0 : Point n) 1))
      (huc : ContinuousOn u (closedBall x (4 * r)))
      (hu : ordinary_subsolution_rhs (pucci L l) (ball x (4 * r)) u (-f))
      (hb : ∀ y ∈ frontier (ball x (4 * r)), u y ≤ 0) :
      ∀ y ∈ closedBall x (4 * r), u y ≤ C * r * (A / 2 ^ k) := by
    induction k generalizing R A f u with
    | zero =>
      have hk : HasCompactSupport f :=
        (isCompact_closedBall x R).of_isClosed_subset (isClosed_tsupport f) hsupp
      rw [pow_zero, div_one]
      exact hbase x r A f u hr hA hc hf hk hi huc hu hb
    | succ k ih =>
      obtain ⟨he, hnext, hout⟩ := source_radius_step hr hD k hR
      obtain ⟨g, m, hgc, hg, hgsupp, hgvol, hgi, hmc, hm, hmb, htrans⟩ :=
        hstep (ball x (4 * r)) x R (r / D ^ (k + 1)) A f isOpen_ball
          (closedBall_subset_ball hout) (by positivity) hA hc hf hsupp hvol hi
      rw [he] at hgvol
      have h4 : 0 < 4 * r := by positivity
      obtain ⟨v, hvc, hv, hv', hvb, _⟩ := exists_ordinary_dirichlet_rhs
        (by omega : 0 < n) hl (in_family_pucci_max hl hlL) h4
        (x := x) (g := -g) hgc.neg.continuousOn (φ := fun _ => 0) continuousOn_const
      have hbound := ih _ (A / 2) g v hnext (half_pos hA) hgc hg hgsupp hgvol hgi hvc hv
        (fun _ hy => (hvb hy).le)
      have hcl := closure_ball x h4.ne'
      have hk : IsCompact (closure (ball x (4 * r))) := by
        rw [hcl]
        exact isCompact_closedBall _ _
      have hle := source_transfer_comparison hn hl hlL hk hc.continuousOn hgc.continuousOn
        hmc hm hmb htrans (by rwa [hcl] : ContinuousOn u (closure (ball x (4 * r))))
        (by rwa [hcl] : ContinuousOn v (closure (ball x (4 * r)))) hu hv' hb
        (fun _ hy => (hvb hy).ge)
      rw [hcl] at hle
      intro y hy
      rw [pow_succ', ← div_div]
      exact (hle y hy).trans (hbound y hy)
  refine ⟨C, hC, ?_⟩
  intro k x r A f u hr
  exact hiter k x r (2 * r) A f u hr (lt_add_of_pos_right _ (by positivity))

end EndpointFN.Foundation

end
