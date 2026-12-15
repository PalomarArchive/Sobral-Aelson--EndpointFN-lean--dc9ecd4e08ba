module

public import EndpointFN.Analysis.Gauge
public import EndpointFN.Frozen.IsModulus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Continuous nondecreasing envelopes for the two Taylor estimates

Sections 4 and 5 use the maximum of a continuous gauge over each initial interval.
Uniform continuity controls its variation when the maximizing radius moves.
-/

public section

open Set Filter
open scoped Topology ENNReal

namespace EndpointFN.Analysis

private theorem continuousOn_running_maximum {D : ℝ} {g w : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 D))
    (hw : ∀ r ∈ Icc 0 D, IsGreatest (Set.image g (Icc 0 r)) (w r)) :
    ContinuousOn w (Icc 0 D) := by
  apply UniformContinuousOn.continuousOn
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) ε hε
  have hsub (x : ℝ) (hx : x ∈ Icc 0 D) (y : ℝ) (hy : y ∈ Icc 0 D)
      (hxy : dist x y < δ) : w x - w y < ε := by
    obtain ⟨s, hs, heq⟩ := (hw x hx).1
    rw [← heq]
    rcases le_or_gt s y with hsy | hsy
    · have hle := (hw y hy).2 (show g s ∈ Set.image g (Icc 0 y) from
        ⟨s, ⟨hs.1, hsy⟩, rfl⟩)
      exact (sub_nonpos.mpr hle).trans_lt hε
    · have hdist : dist s y < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hsy)]
        rw [Real.dist_eq] at hxy
        exact (sub_le_sub_right hs.2 y).trans_lt (lt_of_abs_lt hxy)
      have h := hclose s ⟨hs.1, hs.2.trans hx.2⟩ y hy hdist
      rw [Real.dist_eq] at h
      have hyw : g y ≤ w y := (hw y hy).2 ⟨y, ⟨hy.1, le_rfl⟩, rfl⟩
      exact (sub_le_sub_left hyw (g s)).trans_lt (lt_of_abs_lt h)
  refine ⟨δ, hδ, ?_⟩
  intro x hx y hy hxy
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨hsub x hx y hy hxy, hsub y hy x hx ((dist_comm x y) ▸ hxy)⟩

/-- Sections 4–5. The running maximum of a positive continuous gauge is a modulus
on every shorter interval, including the full interval of definition. -/
theorem exists_running_maximum {D : ℝ} {g : ℝ → ℝ} (hD : 0 < D)
    (hg : ContinuousOn g (Icc 0 D)) (hg₀ : g 0 = 0) (hpos : ∀ r ∈ Ioc 0 D, 0 < g r) :
    ∃ w : ℝ → ℝ, (∀ r ∈ Icc 0 D, IsGreatest (Set.image g (Icc 0 r)) (w r)) ∧
      (∀ r ∈ Icc 0 D, g r ≤ w r) ∧
      ∀ E : ℝ≥0∞, E ≤ ENNReal.ofReal D → is_modulus E w := by
  let w := fun r => sSup (Set.image g (Icc 0 r))
  have hw (r : ℝ) (hr : r ∈ Icc 0 D) : IsGreatest (Set.image g (Icc 0 r)) (w r) :=
    (isCompact_Icc.image_of_continuousOn (hg.mono (Icc_subset_Icc_right hr.2))).isGreatest_sSup
      ⟨g 0, 0, ⟨le_rfl, hr.1⟩, rfl⟩
  have hle (r : ℝ) (hr : r ∈ Icc 0 D) : g r ≤ w r :=
    (hw r hr).2 ⟨r, ⟨hr.1, le_rfl⟩, rfl⟩
  have hzero : w 0 = 0 := by
    obtain ⟨s, hs, heq⟩ := (hw 0 ⟨le_rfl, hD.le⟩).1
    rw [← heq, le_antisymm hs.2 hs.1, hg₀]
  have hmono : MonotoneOn w (Icc 0 D) := fun _ hr _ hs hrs =>
    (hw _ hr).mono (hw _ hs) (Set.image_mono (Icc_subset_Icc_right hrs))
  refine ⟨w, hw, hle, ?_⟩
  intro E hE
  have hsub : {r : ℝ | 0 ≤ r ∧ ENNReal.ofReal r ≤ E} ⊆ Icc 0 D :=
    fun _ hr => ⟨hr.1, (ENNReal.ofReal_le_ofReal_iff hD.le).mp (hr.2.trans hE)⟩
  refine ⟨(continuousOn_running_maximum hg hw).mono hsub, hmono.mono hsub, hzero, ?_, ?_⟩
  · intro r hr
    exact hzero ▸ hmono ⟨le_rfl, hD.le⟩ (hsub hr) hr.1
  · intro r hr hr₀
    exact (hpos r ⟨hr₀, (hsub hr).2⟩).trans_le (hle r (hsub hr))

/-- The lower bound at a quarter radius and the doubling estimate for the running
maximum have constants independent of the diameter. -/
theorem running_maximum_quarter {D a ρ : ℝ} {P w : ℝ → ℝ}
    (ha : 0 < a) (hρ : 0 < ρ) (hρD : ρ ≤ D)
    (hP : ∀ r ∈ Ioc 0 D, 1 ≤ P r) (hmono : AntitoneOn P (Ioc 0 D))
    (hw : ∀ r ∈ Icc 0 D, IsGreatest (Set.image (fun t => t ^ a * P t) (Icc 0 r)) (w r)) :
    (ρ / 4) ^ a ≤ w (ρ / 4) ∧ w ρ ≤ 4 ^ a * w (ρ / 4) := by
  have hq : 0 < ρ / 4 := by positivity
  have hqD := (div_le_self hρ.le (by norm_num : (1 : ℝ) ≤ 4)).trans hρD
  have hmax := hw (ρ / 4) ⟨hq.le, hqD⟩
  have hlow : (ρ / 4) ^ a ≤ w (ρ / 4) :=
    (le_mul_of_one_le_right (Real.rpow_nonneg hq.le a) (hP _ ⟨hq, hqD⟩)).trans
      (hmax.2 ⟨ρ / 4, ⟨hq.le, le_rfl⟩, rfl⟩)
  refine ⟨hlow, ?_⟩
  obtain ⟨s, hs, heq⟩ := (hw ρ ⟨hρ.le, hρD⟩).1
  rw [← heq]
  dsimp only
  rcases hs.1.eq_or_lt with h | hs₀
  · rw [← h, Real.zero_rpow ha.ne', zero_mul]
    exact mul_nonneg (by positivity) ((Real.rpow_nonneg hq.le a).trans hlow)
  have hsD := hs.2.trans hρD
  have hs₄ : s / 4 ≤ s := div_le_self hs₀.le (by norm_num)
  have hP' := hmono (show s / 4 ∈ Ioc 0 D from ⟨by positivity, hs₄.trans hsD⟩)
    (show s ∈ Ioc 0 D from ⟨hs₀, hsD⟩) hs₄
  have hpow : s ^ a = 4 ^ a * (s / 4) ^ a := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (by positivity),
      mul_div_cancel₀ s (by norm_num : (4 : ℝ) ≠ 0)]
  calc
    _ ≤ s ^ a * P (s / 4) := mul_le_mul_of_nonneg_left hP' (Real.rpow_nonneg hs₀.le _)
    _ = 4 ^ a * ((s / 4) ^ a * P (s / 4)) := by rw [hpow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hmax.2 ⟨s / 4, ⟨by positivity,
      div_le_div_of_nonneg_right hs.2 (by norm_num)⟩, rfl⟩) (by positivity)

private theorem exists_envelope_of_ratio {a D K : ℝ} {P : ℝ → ℝ}
    (ha : 0 < a) (hD : 0 < D) (hK : 1 ≤ K)
    (hcont : ContinuousOn P (Ioc 0 D)) (hP : ∀ r ∈ Ioc 0 D, 1 ≤ P r)
    (hmono : AntitoneOn P (Ioc 0 D))
    (hsmall : Tendsto (fun t => t ^ a * P t) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hratio : ∀ s r : ℝ, 0 < s → s ≤ r → r ≤ D → s ^ a * P s / (r ^ a * P r) ≤ K) :
    let g := fun t => t ^ a * P t
    ∃ w : ℝ → ℝ, (∀ r ∈ Icc 0 D, IsGreatest (Set.image g (Icc 0 r)) (w r)) ∧
      (∀ E : ℝ≥0∞, E ≤ ENNReal.ofReal D → is_modulus E w) ∧
      (∀ r ∈ Icc 0 D, g r ≤ w r ∧ w r ≤ K * g r) ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → 2 * ρ ≤ D →
        (ρ / 4) ^ a ≤ w (ρ / 4) ∧ w ρ ≤ 4 ^ a * w (ρ / 4) := by
  intro g
  have hg₀ : g 0 = 0 := by
    dsimp only [g]
    rw [Real.zero_rpow ha.ne', zero_mul]
  have hg : ContinuousOn g (Icc 0 D) := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · subst t
      have hright : ContinuousWithinAt g (Ioi 0) 0 := by
        rw [ContinuousWithinAt, hg₀]
        exact hsmall
      exact (continuousWithinAt_Ioi_iff_Ici.mp hright).mono Icc_subset_Ici_self
    · have hc : ContinuousOn g (Ioc 0 D) :=
        (Real.continuous_rpow_const ha.le).continuousOn.mul hcont
      apply (hc t ⟨h, ht.2⟩).mono_of_mem_nhdsWithin
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds h)] with s hs hs₀
      exact ⟨hs₀, hs.2⟩
  have hpos (r : ℝ) (hr : r ∈ Ioc 0 D) : 0 < g r :=
    mul_pos (Real.rpow_pos_of_pos hr.1 a) (zero_lt_one.trans_le (hP r hr))
  obtain ⟨w, hw, hle, hmod⟩ := exists_running_maximum hD hg hg₀ hpos
  refine ⟨w, hw, hmod, ?_, ?_⟩
  · intro r hr
    refine ⟨hle r hr, ?_⟩
    obtain ⟨s, hs, heq⟩ := (hw r hr).1
    rw [← heq]
    rcases hs.1.eq_or_lt with h | h
    · have hgr : 0 ≤ g r := by
        rcases hr.1.eq_or_lt with hr₀ | hr₀
        · rw [← hr₀, hg₀]
        exact (hpos r ⟨hr₀, hr.2⟩).le
      rw [← h, hg₀]
      exact mul_nonneg (zero_le_one.trans hK) hgr
    · exact (div_le_iff₀ (hpos r ⟨h.trans_le hs.2, hr.2⟩)).mp (hratio s r h hs.2 hr.2)
  · intro ρ hρ _ hρD
    exact running_maximum_quarter ha hρ (by linarith only [hρ, hρD]) hP hmono hw

/-- Section 4. The logarithmic envelope is comparable to the
original gauge, with a comparison constant independent of the diameter. -/
theorem exists_log_pow_envelope {a m : ℝ} (ha : 0 < a) (hm : 0 < m) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ D : ℝ, 0 < D →
      let g := fun t : ℝ => t ^ a * (1 + Real.log (D / t)) ^ m
      ∃ w : ℝ → ℝ, (∀ r ∈ Icc 0 D, IsGreatest (Set.image g (Icc 0 r)) (w r)) ∧
        (∀ E : ℝ≥0∞, E ≤ ENNReal.ofReal D → is_modulus E w) ∧
        (∀ r ∈ Icc 0 D, g r ≤ w r ∧ w r ≤ K * g r) ∧
        ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → 2 * ρ ≤ D →
          (ρ / 4) ^ a ≤ w (ρ / 4) ∧ w ρ ≤ 4 ^ a * w (ρ / 4) := by
  obtain ⟨K, hK, hratio⟩ := log_pow_ratio ha hm
  refine ⟨K, hK, ?_⟩
  intro D hD
  obtain ⟨hc, hP, hmono⟩ := log_pow_regular hm hD
  refine exists_envelope_of_ratio ha hD hK hc hP hmono
    (tendsto_rpow_mul_log_pow ha hm hD) ?_
  intro s r hs hsr hr
  obtain ⟨h₁, h₂⟩ := hratio D hD s r hs hsr hr
  exact h₁.trans h₂

/-- Section 5. The same construction gives a comparable modulus
for the critical gauge, again with uniform control at a quarter radius. -/
theorem exists_exp_sqrt_envelope {a A : ℝ} (ha : 0 < a) (hA : 0 < A) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ D : ℝ, 0 < D →
      let g := fun t : ℝ => t ^ a * Real.exp (A * Real.sqrt (1 + Real.log (D / t)))
      ∃ w : ℝ → ℝ, (∀ r ∈ Icc 0 D, IsGreatest (Set.image g (Icc 0 r)) (w r)) ∧
        (∀ E : ℝ≥0∞, E ≤ ENNReal.ofReal D → is_modulus E w) ∧
        (∀ r ∈ Icc 0 D, g r ≤ w r ∧ w r ≤ K * g r) ∧
        ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → 2 * ρ ≤ D →
          (ρ / 4) ^ a ≤ w (ρ / 4) ∧ w ρ ≤ 4 ^ a * w (ρ / 4) := by
  obtain ⟨K, hK, hratio⟩ := exp_sqrt_ratio ha hA
  refine ⟨K, hK, ?_⟩
  intro D hD
  obtain ⟨hc, hP, hmono⟩ := exp_sqrt_regular hA hD
  refine exists_envelope_of_ratio ha hD hK hc hP hmono
    (tendsto_rpow_mul_exp_sqrt ha hA hD) ?_
  intro s r hs hsr hr
  obtain ⟨h₁, h₂⟩ := hratio D hD s r hs hsr hr
  exact h₁.trans h₂


end EndpointFN.Analysis
