module

public import EndpointFN.Analysis.Gradient
public import EndpointFN.Frozen.C1ModLoc
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith

/-!
# Gradient bounds and the extended modulus seminorm

The essential bound for the ambient function transfers to an everywhere
bound for each continuous affine approximation on its open ball. This gives
uniform control of slopes for the large-distance part of Lemma 4.4.
-/

public section
noncomputable section

open Set Metric Filter MeasureTheory
open scoped Topology ENNReal RealInnerProductSpace

namespace EndpointFN.Analysis

variable {n : ℕ} {U K : Set (Point n)} {u : Point n → ℝ}
  {D : ℝ≥0∞} {w : ℝ → ℝ} {R M : ℝ} {y p : Point n}

/-- On an open set a continuous function satisfies its a.e. upper bound everywhere. -/
theorem le_of_ae_le_on_open {f : Point n → ℝ} (hf : Continuous f)
    (hU : IsOpen U) (h : ∀ᵐ t ∂volume.restrict U, f t ≤ M) :
    ∀ t ∈ U, f t ≤ M := by
  have hmax : (fun t ↦ max (f t) M) =ᵐ[volume.restrict U] fun _ ↦ M :=
    h.mono fun _ ht ↦ max_eq_right ht
  have heq := Measure.eqOn_open_of_ae_eq hmax hU
    (hf.max continuous_const).continuousOn continuousOn_const
  exact fun _ ht ↦ max_eq_right_iff.mp (heq ht)

/-- Estimate the prescribed slope using the essential bound only on the ambient set. -/
theorem norm_le_of_expands_at (hu : MemLp u ⊤ (volume.restrict U))
    (hR : 0 < R) (hball : ball y R ⊆ U) (hy : expands_at u w R M y p) :
    ‖p‖ ≤ 2 * ((eLpNorm u ⊤ (volume.restrict U)).toReal / R + M * w R) := by
  let N := (eLpNorm u ⊤ (volume.restrict U)).toReal
  have h : ∀ t ∈ ball y R, |u y + ⟪p, t - y⟫| ≤ N + M * R * w R := by
    refine le_of_ae_le_on_open ?_ isOpen_ball ?_
    · exact (continuous_const.add
        (continuous_const.inner (continuous_id.sub continuous_const))).abs
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae_restrict_of_subset hball (ae_le_lpNorm_exponent_top hu)] with t ht htu
    rw [Real.norm_eq_abs] at htu
    calc
      |u y + ⟪p, t - y⟫| = |u t - (u t - u y - ⟪p, t - y⟫)| := by
        rw [sub_sub, sub_sub_cancel]
      _ ≤ |u t| + affineError u y p t := abs_sub _ _
      _ ≤ N + M * R * w R := add_le_add htu (hy R hR le_rfl t ht)
  apply (mul_le_mul_iff_left₀ hR).mp
  calc
    ‖p‖ * R ≤ 2 * (N + M * R * w R) := norm_mul_radius_le_of_affine_bound (u y) hR h
    _ = 2 * (N / R + M * w R) * R := by
      rw [mul_assoc 2, add_mul, div_mul_cancel₀ _ hR.ne', mul_right_comm M]

/-- The supremum of the distinct-pair quotients is bounded by any common real bound. -/
theorem modulusSeminorm_le_of_div_le (hw : is_modulus D w) (hK : ediam K ≤ D)
    {v : Point n → Point n} (h : ∀ x ∈ K, ∀ z ∈ K, x ≠ z →
      ‖v x - v z‖ / w (dist x z) ≤ M) :
    modulusSeminorm K v hw hK ≤ ENNReal.ofReal M := by
  refine iSup_le fun x ↦ iSup_le fun hx ↦ iSup_le fun z ↦ iSup_le fun hz ↦ iSup_le fun hne ↦ ?_
  have hd : ENNReal.ofReal (dist x z) ≤ D := by
    rw [← edist_dist]
    exact (edist_le_ediam_of_mem hx hz).trans hK
  have hw' := hw.2.2.2.2 _ ⟨dist_nonneg, hd⟩ (dist_pos.mpr hne)
  rw [edist_dist, dist_eq_norm (v x), ← ENNReal.ofReal_div_of_pos hw']
  exact ENNReal.ofReal_le_ofReal (h x hx z hz hne)

/-- The empty set contributes no quotients. -/
theorem modulusSeminorm_empty (v : Point n → Point n) (hw : is_modulus D w)
    (hK : ediam (∅ : Set (Point n)) ≤ D) : modulusSeminorm ∅ v hw hK = 0 := by
  apply le_antisymm _ bot_le
  exact iSup_le fun x ↦ iSup_le fun hx ↦ (notMem_empty x hx).elim

/-- Combine a local modulus and a uniform oscillation bound by splitting at radius R. -/
theorem modulusSeminorm_le_of_local_bound (hw : is_modulus D w) (hK : ediam K ≤ D)
    (hR : 0 < R) (hD : ENNReal.ofReal R ≤ D) {A : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M)
    {v : Point n → Point n}
    (hsmall : ∀ x ∈ K, ∀ z ∈ K, 0 < dist x z → dist x z < R →
      ‖v x - v z‖ ≤ M * w (dist x z))
    (hosc : ∀ x ∈ K, ∀ z ∈ K, ‖v x - v z‖ ≤ A) :
    modulusSeminorm K v hw hK ≤ ENNReal.ofReal (M + A / w R) := by
  have hwR := hw.2.2.2.2 R ⟨hR.le, hD⟩ hR
  apply modulusSeminorm_le_of_div_le
  intro x hx z hz hne
  have hd := dist_pos.mpr hne
  have hdD : ENNReal.ofReal (dist x z) ≤ D := by
    rw [← edist_dist]
    exact (edist_le_ediam_of_mem hx hz).trans hK
  have hwd := hw.2.2.2.2 _ ⟨hd.le, hdD⟩ hd
  rcases lt_or_ge (dist x z) R with h | h
  · exact ((div_le_iff₀ hwd).mpr (hsmall x hx z hz hd h)).trans
      (le_add_of_nonneg_right (div_nonneg hA hwR.le))
  have hwle := hw.2.1 ⟨hR.le, hD⟩ ⟨hd.le, hdD⟩ h
  calc
    ‖v x - v z‖ / w (dist x z) ≤ A / w (dist x z) :=
      div_le_div_of_nonneg_right (hosc x hx z hz) hwd.le
    _ ≤ A / w R := div_le_div_of_nonneg_left hA hwR hwle
    _ ≤ M + A / w R := le_add_of_nonneg_left hM

/-- The global seminorm bound for expansions centered on an arbitrary set. -/
theorem modulusSeminorm_gradient_le (hn : 2 ≤ n) (hw : is_modulus (ediam U) w)
    (hu : MemLp u ⊤ (volume.restrict U)) (hK : ediam K ≤ ediam U)
    (hR : 0 < R) (hball : ∀ y ∈ K, ball y R ⊆ U) (hM : 0 ≤ M)
    (h : ∀ y ∈ K, expands_at u w R M y (gradient u y)) :
    modulusSeminorm K (gradient u) hw hK ≤
      ENNReal.ofReal (8 * M) + ENNReal.ofReal (8 / w (R / 4)) *
        (eLpNorm u ⊤ (volume.restrict U) / ENNReal.ofReal R +
          ENNReal.ofReal (M * w R)) := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · rw [modulusSeminorm_empty]
    exact bot_le
  have hD := ofReal_radius_le_ediam hn hR (hball y hy)
  have hquarter : 0 < R / 4 := by positivity
  have hquarter' : R / 4 ≤ R := by linarith only [hR]
  have hD' := (ENNReal.ofReal_le_ofReal hquarter').trans hD
  have hwR := hw.2.2.2.2 R ⟨hR.le, hD⟩ hR
  have hwR' := hw.2.2.2.2 (R / 4) ⟨hquarter.le, hD'⟩ hquarter
  let N := (eLpNorm u ⊤ (volume.restrict U)).toReal
  let B := N / R + M * w R
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hB : 0 ≤ B := add_nonneg (div_nonneg hN hR.le) (mul_nonneg hM hwR.le)
  have hsmall : ∀ x ∈ K, ∀ z ∈ K, 0 < dist x z → dist x z < R / 4 →
      ‖gradient u x - gradient u z‖ ≤ 8 * M * w (dist x z) :=
    fun x hx z hz hd hdR ↦ norm_sub_le_of_expands_at (h x hx) (h z hz) hd
      (hdR.le.trans hquarter')
  have hgrad : ∀ x ∈ K, ‖gradient u x‖ ≤ 2 * B :=
    fun x hx ↦ norm_le_of_expands_at hu hR (hball x hx) (h x hx)
  have hosc : ∀ x ∈ K, ∀ z ∈ K, ‖gradient u x - gradient u z‖ ≤ 8 * B := by
    intro x hx z hz
    exact (norm_sub_le _ _).trans ((add_le_add (hgrad x hx) (hgrad z hz)).trans
      (by linarith only [hB]))
  refine (modulusSeminorm_le_of_local_bound hw hK hquarter hD'
    (by positivity) (by positivity) hsmall hosc).trans_eq ?_
  rw [← div_mul_eq_mul_div, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (p := 8 / w (R / 4)) (by positivity)]
  dsimp only [B, N]
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_div_of_pos hR, ENNReal.ofReal_toReal hu.eLpNorm_ne_top]

/-- The seminorm estimate holds when each center merely has some fixed slope. -/
theorem modulusSeminorm_gradient_bound (hn : 2 ≤ n) (hw : is_modulus (ediam U) w)
    (hu : MemLp u ⊤ (volume.restrict U)) (hK : ediam K ≤ ediam U)
    (hR : 0 < R) (hball : ∀ y ∈ K, ball y R ⊆ U) (hM : 0 ≤ M)
    (h : ∀ y ∈ K, ∃ p, expands_at u w R M y p) :
    let N := modulusSeminorm K (gradient u) hw hK
    N < ⊤ ∧ N ≤ ENNReal.ofReal (8 * M) + ENNReal.ofReal (8 / w (R / 4)) *
      (eLpNorm u ⊤ (volume.restrict U) / ENNReal.ofReal R + ENNReal.ofReal (M * w R)) := by
  have hg : ∀ y ∈ K, expands_at u w R M y (gradient u y) := by
    intro y hy
    obtain ⟨p, hp⟩ := h y hy
    have hD := ofReal_radius_le_ediam hn hR (hball y hy)
    rw [(hasGradientAt_of_expands_at hw hD hR hp).gradient]
    exact hp
  have hle := modulusSeminorm_gradient_le hn hw hu hK hR hball hM hg
  have hdiv := ENNReal.div_lt_top hu.eLpNorm_ne_top (ENNReal.ofReal_ne_zero_iff.mpr hR)
  exact ⟨hle.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.mpr ⟨hdiv, ENNReal.ofReal_lt_top⟩)⟩), hle⟩

end EndpointFN.Analysis
end
end
