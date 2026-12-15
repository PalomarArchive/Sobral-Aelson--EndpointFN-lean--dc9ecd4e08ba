module

public import EndpointFN.Foundation.WeakSeries
public import EndpointFN.Frozen.Pucci
import EndpointFN.Foundation.PucciFamily
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-! # Summing strong supersolutions of the maximal Pucci inequality

We sum the Hessians entrywise and use subadditivity on every finite
subfamily. Nonnegative forcing gives monotone lower bounds on the negative
Pucci operator. The resulting barrier uses the pointwise sum on the closure.
-/

public section

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace EndpointFN.Foundation

variable {n : ℕ} {p l L K : ℝ}

private theorem exists_sym_tsum (A : ℕ → Sym n) :
    ∃ X : Sym n, ∀ i j, X.val i j = tsum (fun k => (A k).val i j) := by
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => tsum (fun k => (A k).val i j)
  have hs : M.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    rw [star_trivial]
    exact tsum_congr fun k => by
      have hA : (A k).val.IsHermitian := (A k).property
      simpa only [star_trivial] using hA.apply i j
  exact ⟨⟨M, hs⟩, fun _ _ => rfl⟩

private theorem hasSum_sym_of_entries {A : ℕ → Sym n} {X : Sym n}
    (hs : ∀ i j, Summable (fun k => (A k).val i j))
    (he : ∀ i j, X.val i j = tsum (fun k => (A k).val i j)) : HasSum A X := by
  change Tendsto (fun s : Finset ℕ => ∑ k ∈ s, A k) atTop (𝓝 X)
  apply tendsto_subtype_rng.mpr
  change Tendsto (fun s : Finset ℕ => ((∑ k ∈ s, A k).val : Fin n → Fin n → ℝ))
    atTop (𝓝 (X.val : Fin n → Fin n → ℝ))
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  simp only [AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply, he]
  exact (hs i j).hasSum

/-- A summable family of matrices preserves the one-sided strong inequality. -/
theorem pucci_max_le_neg_tsum (hl : 0 < l) (hlL : l ≤ L) {A : ℕ → Sym n}
    {X : Sym n} (hs : HasSum A X) {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k)
    (ha : ∀ k, pucci L l (A k) ≤ -f k) : pucci L l X ≤ -tsum f := by
  have hfin (s : Finset ℕ) : pucci L l (∑ k ∈ s, A k) ≤ -(∑ k ∈ s, f k) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, pucci_zero, neg_zero, le_refl]
    | @insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk, neg_add]
      exact (pucci_triangle hlL _ _).trans (add_le_add (ha k) ih)
  have ht : Tendsto (fun s : Finset ℕ => -pucci L l (∑ k ∈ s, A k)) atTop
      (𝓝 (-pucci L l X)) :=
    (((in_family_pucci_max (n := n) hl hlL).1.1.tendsto X).comp hs).neg
  apply le_neg.mpr
  apply Real.tsum_le_of_sum_le hf
  intro u
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop u] with s hu
  exact (Finset.sum_le_sum_of_subset_of_nonneg hu (fun k _ _ => hf k)).trans
    (le_neg.mp (hfin s))

/-- The pointwise sum is a strong barrier. Here d records the actual first
weak derivatives used to witness each test and to control its series. -/
theorem strong_barrier_of_summable (hp : 1 ≤ p) (hl : 0 < l) (hlL : l ≤ L)
    {b : Point n → ℝ} {f v : ℕ → Point n → ℝ} {d : ℕ → Fin n → Point n → ℝ}
    {H : ℕ → Point n → Sym n} {c : ℕ → ℝ}
    (hf : ∀ k, ∀ᵐ x ∂volume.restrict (ball 0 1), 0 ≤ f k x)
    (hb : ∀ᵐ x ∂volume.restrict (ball 0 1), b x ≤ tsum (fun k => f k x))
    (hc : Summable c) (hvc : ∀ k, ContinuousOn (v k) (closedBall 0 1))
    (hvb : ∀ k, ∀ x ∈ closedBall 0 1, 0 ≤ v k x ∧ v k x ≤ c k)
    (hd : ∀ k i, weak_partial (ball 0 1) (v k) (d k i) i)
    (hH : ∀ k i j, weak_partial (ball 0 1) (d k i) (fun x => (H k x).val i j) j)
    (hsd : ∀ i, tsum (fun k => eLpNorm (d k i) (ENNReal.ofReal p)
      (volume.restrict (ball 0 1))) ≠ ∞)
    (hsH : ∀ i j, tsum (fun k => eLpNorm (fun x => (H k x).val i j)
      (ENNReal.ofReal p) (volume.restrict (ball 0 1))) ≠ ∞)
    (ha : ∀ k, ∀ᵐ x ∂volume.restrict (ball 0 1), pucci L l (H k x) ≤ -f k x)
    (hK : tsum c ≤ K * (eLpNorm b n (volume.restrict (ball 0 1))).toReal) :
    ∃ (u : Point n → ℝ) (X : Point n → Sym n), sobolev_test p (ball 0 1) u X ∧
      ContinuousOn u (closedBall 0 1) ∧ (∀ x ∈ closedBall 0 1, 0 ≤ u x) ∧
      (∀ᵐ x ∂volume.restrict (ball 0 1), pucci L l (X x) ≤ -b x) ∧
      ∀ x ∈ ball 0 1, u x ≤ K * (eLpNorm b n (volume.restrict (ball 0 1))).toReal := by
  let μ := volume.restrict (ball (0 : Point n) 1)
  have : IsFiniteMeasure (volume.restrict (ball (0 : Point n) 1)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hp0 := zero_lt_one.trans_le hp
  have hbound (k : ℕ) (x : Point n) (hx : x ∈ closedBall 0 1) : ‖v k x‖ ≤ c k := by
    rw [Real.norm_of_nonneg (hvb k x hx).1]
    exact (hvb k x hx).2
  have hu := continuousOn_tsum hvc hc hbound
  have hsv : tsum (fun k => eLpNorm (v k) (ENNReal.ofReal p) μ) ≠ ∞ := by
    apply tsum_eLpNorm_ne_top_of_bound hc (fun k =>
      ((hvc k).mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)
    intro k
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_ball] with x hx
    exact hbound k x (ball_subset_closedBall hx)
  have hlocal {w : ℕ → Point n → ℝ}
      (hw : tsum (fun k => eLpNorm (w k) (ENNReal.ofReal p) μ) ≠ ∞) :
      local_lp p (ball 0 1) (fun x => tsum (fun k => w k x)) :=
    ⟨hp0, isOpen_ball, fun _ _ hs =>
      (memLp_tsum_of_tsum_eLpNorm hp hw).mono_measure (Measure.restrict_mono_set _ hs)⟩
  choose X he using fun x => exists_sym_tsum (fun k => H k x)
  refine ⟨fun x => tsum (fun k => v k x), X, ?_, hu, ?_, ?_, ?_⟩
  · refine ⟨hp0, isOpen_ball, hu.mono ball_subset_closedBall, hlocal hsv,
      fun i x => tsum (fun k => d k i x), fun i =>
      ⟨hlocal (w := fun k => d k i) (hsd i),
        weak_partial_tsum hp hsv (hsd i) (fun k => hd k i), ?_⟩⟩
    intro j
    have heq : (fun x => (X x).val i j) = fun x => tsum (fun k => (H k x).val i j) :=
      funext fun x => he x i j
    rw [heq]
    exact ⟨hlocal (w := fun k x => (H k x).val i j) (hsH i j),
      weak_partial_tsum (v := fun k => d k i) (w := fun k x => (H k x).val i j)
        hp (hsd i) (hsH i j) (fun k => hH k i j)⟩
  · exact fun x hx => tsum_nonneg fun k => (hvb k x hx).1
  · have hs : ∀ᵐ x ∂μ, ∀ i j, Summable (fun k => (H k x).val i j) := by
      refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
      filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top
        (f := fun k x => (H k x).val i j) (ENNReal.one_le_ofReal.mpr hp) (hsH i j)]
        with x hx using hx.of_norm
    filter_upwards [hs, hb, ae_all_iff.mpr hf, ae_all_iff.mpr ha] with x hx hxb hxf hxa
    exact (pucci_max_le_neg_tsum hl hlL
      (hasSum_sym_of_entries (A := fun k => H k x) hx (he x)) hxf hxa).trans
        (neg_le_neg hxb)
  · intro x hx
    have hxc := ball_subset_closedBall hx
    exact (Summable.tsum_le_tsum (fun k => (hvb k x hxc).2)
      (hc.of_norm_bounded fun k => hbound k x hxc) hc).trans hK

end EndpointFN.Foundation

end
