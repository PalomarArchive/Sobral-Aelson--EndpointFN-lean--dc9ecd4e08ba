module

public import EndpointFN.Frozen.SobolevTest
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Series of weak derivatives

Absolute summability of the Lᵖ norms ensures that the literal pointwise
series represents its Lᵖ limit. On a finite measure domain it also permits
termwise integration against each compactly supported smooth test.
-/

public section

open Set Filter MeasureTheory
open scoped ENNReal

namespace EndpointFN.Foundation

variable {n : ℕ} {p : ℝ} {μ : Measure (Point n)} {v : ℕ → Point n → ℝ}

private theorem memLp_term_of_tsum_eLpNorm
    (hv : tsum (fun k => eLpNorm (v k) (ENNReal.ofReal p) μ) ≠ ∞) (k : ℕ) :
    MemLp (v k) (ENNReal.ofReal p) μ :=
  memLp_iff.mpr (lt_of_le_of_lt (ENNReal.le_tsum (f := fun j => eLpNorm (v j) (ENNReal.ofReal p) μ) k) hv.lt_top)

/-- The pointwise series is the representative used in the weak identities. -/
theorem memLp_tsum_of_tsum_eLpNorm (hp : 1 ≤ p)
    (hv : tsum (fun k => eLpNorm (v k) (ENNReal.ofReal p) μ) ≠ ∞) :
    MemLp (fun x => tsum (fun k => v k x)) (ENNReal.ofReal p) μ := by
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  let V (k : ℕ) := (memLp_term_of_tsum_eLpNorm hv k).toLp (v k)
  have hs : tsum (fun k => ‖V k‖ₑ) ≠ ∞ := by
    simpa only [V, Lp.enorm_toLp] using hv
  have he : ∀ᵐ x ∂μ, ∀ k, V k x = v k x :=
    ae_all_iff.mpr fun k => (memLp_term_of_tsum_eLpNorm hv k).coeFn_toLp
  apply (Lp.memLp (tsum V)).ae_eq
  filter_upwards [Lp.coeFn_tsum hs, he] with x hx hxv
  exact hx.trans (tsum_congr hxv)

/-- A uniform majorant for the values controls the sum of the Lᵖ norms. -/
theorem tsum_eLpNorm_ne_top_of_bound [IsFiniteMeasure μ] {q : ℝ≥0∞} {c : ℕ → ℝ}
    (hc : Summable c) (hv : ∀ k, AEStronglyMeasurable (v k) μ)
    (hb : ∀ k, ∀ᵐ x ∂μ, ‖v k x‖ ≤ c k) :
    tsum (fun k => eLpNorm (v k) q μ) ≠ ∞ := by
  refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum fun k =>
    eLpNorm_le_of_ae_bound (p := q) (hv k) (hb k)) ?_)
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg
    (inv_nonneg.mpr ENNReal.toReal_nonneg) (measure_ne_top μ univ))
    hc.tsum_ofReal_ne_top.lt_top

private theorem integral_tsum_mul_of_tsum_eLpNorm [IsFiniteMeasure μ] (hp : 1 ≤ p)
    (hv : tsum (fun k => eLpNorm (v k) (ENNReal.ofReal p) μ) ≠ ∞)
    {ψ : Point n → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    (∫ x, tsum (fun k => v k x) * ψ x ∂μ) = tsum (fun k => ∫ x, v k x * ψ x ∂μ) := by
  have hm (k : ℕ) : AEStronglyMeasurable (fun x => v k x * ψ x) μ :=
    (memLp_term_of_tsum_eLpNorm hv k).aestronglyMeasurable.mul hψ.aestronglyMeasurable
  let C := μ univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal p).toReal)
  have hC : C < ∞ := by
    apply ENNReal.rpow_lt_top_of_nonneg _ (measure_ne_top μ univ)
    rw [ENNReal.toReal_one, ENNReal.toReal_ofReal (zero_le_one.trans hp), div_one,
      sub_nonneg, one_div]
    exact inv_le_one_of_one_le₀ hp
  have hbound (k : ℕ) : (∫⁻ x, ‖v k x * ψ x‖ₑ ∂μ) ≤
      eLpNorm (v k) (ENNReal.ofReal p) μ * C * eLpNorm ψ ∞ μ := by
    rw [← eLpNorm_one_eq_lintegral_enorm (hm k)]
    exact (eLpNorm_smul_le_eLpNorm_mul_eLpNorm_top_of_pos
      (φ := v k) (f := ψ) 1 zero_lt_one).trans (mul_le_mul_left
        (eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos
          (ENNReal.one_le_ofReal.mpr hp) zero_lt_one) _)
  simp_rw [← tsum_mul_right]
  apply integral_tsum hm
  refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum hbound) ?_)
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hv.lt_top hC)
    (hψ.memLp_top_of_hasCompactSupport hc μ).eLpNorm_lt_top

/-- Termwise weak differentiation with the same representatives on the whole domain. -/
theorem weak_partial_tsum {U : Set (Point n)} [IsFiniteMeasure (volume.restrict U)]
    {w : ℕ → Point n → ℝ} {i : Fin n} (hp : 1 ≤ p)
    (hv : tsum (fun k => eLpNorm (v k) (ENNReal.ofReal p) (volume.restrict U)) ≠ ∞)
    (hw : tsum (fun k => eLpNorm (w k) (ENNReal.ofReal p) (volume.restrict U)) ≠ ∞)
    (hd : ∀ k, weak_partial U (v k) (w k) i) :
    weak_partial U (fun x => tsum (fun k => v k x)) (fun x => tsum (fun k => w k x)) i := by
  have hvI : IntegrableOn (fun x => tsum (fun k => v k x)) U volume :=
    (memLp_tsum_of_tsum_eLpNorm hp hv).integrable (ENNReal.one_le_ofReal.mpr hp)
  have hwI : IntegrableOn (fun x => tsum (fun k => w k x)) U volume :=
    (memLp_tsum_of_tsum_eLpNorm hp hw).integrable (ENNReal.one_le_ofReal.mpr hp)
  refine ⟨(hd 0).1, hvI.locallyIntegrableOn, hwI.locallyIntegrableOn, ?_⟩
  intro ψ hψ hc hs
  let e : Point n := EuclideanSpace.single i 1
  have hD : Continuous (fun x => fderiv ℝ ψ x e) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  rw [integral_tsum_mul_of_tsum_eLpNorm hp hv hD (hc.fderiv_apply ℝ e),
    integral_tsum_mul_of_tsum_eLpNorm hp hw hψ.continuous hc, ← tsum_neg]
  exact tsum_congr fun k => (hd k).2.2.2 ψ hψ hc hs

end EndpointFN.Foundation

end
