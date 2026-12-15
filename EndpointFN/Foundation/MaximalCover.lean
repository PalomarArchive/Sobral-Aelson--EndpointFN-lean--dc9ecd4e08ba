module

public import EndpointFN.Frozen.Point
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # A finite cover estimate for the uncentered maximal operator

Only compact subsets are measured here. The same selection is used later
for the open set on which a continuous source must be redistributed.
-/

@[expose] public section

open MeasureTheory Metric Set Filter

namespace EndpointFN.Foundation

variable {n : ℕ} {a r : ℝ} {f : Point n → ℝ} {K : Set (Point n)}

/-- The unnormalized Euclidean volume factors are retained. -/
theorem real_volume_ball (x : Point n) (hr : 0 < r) :
    volume.real (ball x r) = r ^ n * volume.real (ball (0 : Point n) 1) := by
  have hdim : Module.finrank ℝ (Point n) = n := finrank_euclideanSpace_fin
  rw [Measure.real_def, Measure.addHaar_ball_of_pos volume _ hr, hdim,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), Measure.real_def]

theorem positive_real_volume_ball (x : Point n) (hr : 0 < r) :
    0 < volume.real (ball x r) :=
  ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne

/-- The disjoint balls still cover after a factor 7/2 enlargement. -/
theorem compact_ball_selection {ι : Type*} {S : Set ι} {x : ι → Point n} {ρ : ι → ℝ}
    (hK : IsCompact K) (hc : K ⊆ ⋃ i ∈ S, ball (x i) (ρ i)) :
    ∃ I : Finset ι, (↑I : Set ι) ⊆ S ∧
      (↑I : Set ι).PairwiseDisjoint (fun i => ball (x i) (ρ i)) ∧
      K ⊆ ⋃ i ∈ I, ball (x i) (7/2 * ρ i) := by
  classical
  obtain ⟨T,hTS,hfin,hTK⟩ := hK.elim_finite_subcover_image
    (c := fun i => ball (x i) (ρ i)) (fun _ _ => isOpen_ball) hc
  obtain ⟨R,hR⟩ := (hfin.image ρ).bddAbove
  obtain ⟨I,hIT,hd,hc'⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball
    T x ρ R (fun i hi => hR (mem_image_of_mem _ hi)) (7/2) (by norm_num)
  have hi := hfin.subset hIT
  refine ⟨hi.toFinset, by simpa using hIT.trans hTS, by simpa using hd, hTK.trans ?_⟩
  refine iUnion₂_subset fun i hit => ?_
  obtain ⟨j,hj,hij⟩ := hc' i hit
  exact hij.trans (subset_iUnion₂_of_subset j (hi.mem_toFinset.mpr hj) Subset.rfl)

/-- Union of balls with average strictly above a. -/
def high_average (f : Point n → ℝ) (a : ℝ) : Set (Point n) :=
  ⋃ p ∈ {p : Point n × ℝ | 0 < p.2 ∧
    a * volume.real (ball p.1 p.2) < ∫ y in ball p.1 p.2, f y}, ball p.1 p.2

theorem isOpen_high_average (f : Point n → ℝ) (a : ℝ) : IsOpen (high_average f a) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball

theorem ball_subset_high_average {x : Point n} (hr : 0 < r)
    (h : a * volume.real (ball x r) < ∫ y in ball x r, f y) :
    ball x r ⊆ high_average f a :=
  subset_iUnion₂_of_subset (x,r) ⟨hr,h⟩ Subset.rfl

theorem mem_high_average_of_lt {x : Point n} (hc : ContinuousAt f x)
    (hi : Integrable f) (h : a < f x) : x ∈ high_average f a := by
  obtain ⟨b,hb,hb'⟩ := exists_between h
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (hc.eventually (lt_mem_nhds hb'))
  apply ball_subset_high_average hr _ (mem_ball_self hr)
  calc
    _ < b * volume.real (ball x r) := mul_lt_mul_of_pos_right hb (positive_real_volume_ball x hr)
    _ = ∫ _ in ball x r, b := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ _ := by
      have : IsFiniteMeasure (volume.restrict (ball x r)) :=
        isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
      exact setIntegral_mono_on (integrable_const b) hi.integrableOn measurableSet_ball
        (fun _ hy => (hs hy).le)

/-- Weak (1,1), with numerical factor rounded up to 4^n. -/
theorem compact_high_average_bound (hi : Integrable f) (hf : ∀ y, 0 ≤ f y)
    (ha : 0 < a) (hk : IsCompact K) (hs : K ⊆ high_average f a) :
    a * volume.real K ≤ 4 ^ n * ∫ y, f y := by
  obtain ⟨I,hI,hd,hc⟩ := compact_ball_selection (x := Prod.fst) (ρ := Prod.snd) hk hs
  let B := fun i : Point n × ℝ => ball i.1 i.2
  let D := fun i : Point n × ℝ => ball i.1 (7/2 * i.2)
  have hfin : volume (⋃ i ∈ I, D i) ≠ ⊤ :=
    (measure_biUnion_lt_top (f := D) I.finite_toSet (fun _ _ => measure_ball_lt_top)).ne
  have hb : volume.real K ≤ ∑ i ∈ I, volume.real (D i) :=
    (measureReal_mono hc hfin).trans (measureReal_biUnion_finset_le I D)
  have hsum : ∑ i ∈ I, (∫ y in B i, f y) ≤ ∫ y, f y := by
    rw [← integral_biUnion_finset I (s := B) (fun _ _ => measurableSet_ball)
      hd (fun _ _ => hi.integrableOn)]
    exact setIntegral_le_integral hi (Eventually.of_forall hf)
  refine (mul_le_mul_of_nonneg_left hb ha.le).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left hsum (show 0 ≤ (4:ℝ)^n by positivity)))
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i him => ?_
  have hr := (hI him).1
  have hi' := (hI him).2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hi'.le (show 0 ≤ (4:ℝ)^n by positivity))
  unfold D
  rw [real_volume_ball _ (show 0 < 7/2*i.2 by positivity), mul_pow, mul_assoc ((7/2:ℝ)^n), ← real_volume_ball i.1 hr,
    mul_left_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    (mul_nonneg ha.le measureReal_nonneg)

end EndpointFN.Foundation

end
