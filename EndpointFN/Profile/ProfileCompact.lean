module

public import EndpointFN.Frozen.LocalLp
public import EndpointFN.Frozen.LocalWeakLp
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.Linarith

/-! # Compact tests and the critical exponent in Proposition 7.1

The value of the source at the origin is unrestricted. Off any neighborhood
of zero, continuity on the punctured unit ball gives a bound on each compact
test set. This reduces strong local membership to one ball about the origin.
-/

public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace EndpointFN.Profile

variable {n : ℕ} {α p R : ℝ} {g : Point n → ℝ} {K : Set (Point n)}

/-- The critical homogeneity identity and the strict lower bound for p. -/
theorem profile_critical_exponent (hn : 2 ≤ n) (ha : 0 < α) (ha1 : α < 1) :
    let p := (n : ℝ) / (1 - α)
    1 < p ∧ 1 - (n : ℝ) / p = α ∧ p * (1 - α) = n ∧
      ∀ r : ℝ, 0 < r → r ^ (α - 1) = r ^ (-(n : ℝ) / p) := by
  intro p
  have hd := sub_pos.mpr ha1
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hp : 1 < p := (one_lt_div hd).mpr (by linarith only [ha, hn'])
  have he : p * (1 - α) = n := div_mul_cancel₀ _ hd.ne'
  have hq : (n : ℝ) / p = 1 - α := (div_eq_iff (zero_lt_one.trans hp).ne').mpr
    (by rw [mul_comm, he])
  refine ⟨hp, by rw [hq, sub_sub_cancel], he, ?_⟩
  intro r _
  rw [neg_div, hq, neg_sub]

/-- Measurability on the unit ball with arbitrary value at zero. -/
theorem profile_measurable (hn : 2 ≤ n)
    (hg : ContinuousOn g (ball 0 1 \ {0})) :
    AEStronglyMeasurable g (volume.restrict (ball 0 1)) := by
  have : NeZero n := ⟨by omega⟩
  have hs : (ball (0 : Point n) 1 : Set (Point n)) =ᵐ[volume] ball 0 1 \ {0} := by
    filter_upwards [volume.ae_ne (0 : Point n)] with x hx
    simp [hx]
  rw [Measure.restrict_congr_set hs]
  exact hg.aestronglyMeasurable (measurableSet_ball.diff (measurableSet_singleton _))

/-- Control on every compact set away from the singular point. -/
theorem profile_annular_bound (hg : ContinuousOn g (ball 0 1 \ {0}))
    (hK : IsCompact K) (hsub : K ⊆ ball 0 1) (hR : 0 < R) :
    ∃ C : ℝ, ∀ x ∈ K \ ball 0 R, |g x| ≤ C := by
  have hs : K \ ball 0 R ⊆ ball (0 : Point n) 1 \ {0} := by
    rintro x ⟨hx, hxr⟩
    refine ⟨hsub hx, ?_⟩
    rintro rfl
    exact hxr (mem_ball_self hR)
  simpa only [Real.norm_eq_abs] using
    (hK.diff isOpen_ball).exists_bound_of_continuousOn (hg.mono hs)

/-- Membership on one neighborhood of zero suffices for every compact test. -/
theorem profile_local_lp_of_ball (hn : 2 ≤ n) (hp : 0 < p)
    (hg : ContinuousOn g (ball 0 1 \ {0})) (hR : 0 < R)
    (hint : MemLp g (ENNReal.ofReal p) (volume.restrict (ball 0 R))) :
    local_lp p (ball 0 1) g := by
  refine ⟨hp, isOpen_ball, ?_⟩
  intro K hK hsub
  let A := K \ ball (0 : Point n) R
  have hA : IsCompact A := hK.diff isOpen_ball
  have hm := (profile_measurable hn hg).mono_measure
    (Measure.restrict_mono_set _ (show A ⊆ ball 0 1 from sdiff_subset.trans hsub))
  obtain ⟨C, hC⟩ := profile_annular_bound hg hK hsub hR
  have hb : MemLp g ⊤ (volume.restrict A) := by
    refine memLp_top_of_bound hm C ?_
    filter_upwards [ae_restrict_mem hA.measurableSet] with x hx
    rw [Real.norm_eq_abs]
    exact hC x hx
  have : IsFiniteMeasure (volume.restrict A) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hA.measure_lt_top⟩
  have hf := hb.mono_exponent (le_top : ENNReal.ofReal p ≤ ⊤)
  have hs : K ⊆ A ∪ ball 0 R := by
    intro x hx
    exact or_iff_not_imp_right.mpr fun h => ⟨hx, h⟩
  exact (hf.add_measure hint).mono_measure
    ((Measure.restrict_mono_set _ hs).trans (Measure.restrict_union_le _ _))

end EndpointFN.Profile

end
