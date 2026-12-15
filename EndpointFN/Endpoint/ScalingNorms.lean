module

public import EndpointFN.Frozen.Excess
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic.Ring

/-!
# Change of scale for the norms in Lemma 3.2

On open balls the pullback by a positive dilation followed by a translation
changes the volume by a constant factor. At exponent infinity the factor
drops out. Both directions of the affine correspondence are needed to
identify the infima.
-/

public section

open Set Metric MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace EndpointFN.Endpoint

variable {n : ℕ} {r R p : ℝ} {f : Point n → ℝ} {x : Point n}

private theorem eLpNorm_pullback (hr : 0 < r) (f : Point n → ℝ) (x : Point n)
    (t : ℝ) (q : ℝ≥0∞) :
    eLpNorm (fun y => f (x + r • y)) q (volume.restrict (ball 0 t)) =
      ENNReal.ofReal (r ^ n)⁻¹ ^ (1 / q).toReal *
        eLpNorm f q (volume.restrict (ball x (t * r))) := by
  let T := fun y : Point n => x + r • y
  have hm : MeasurableEmbedding T :=
    ((Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft x)).measurableEmbedding
  have hball : Set.preimage T (ball x (t * r)) = ball 0 t := by
    ext y
    rw [mem_preimage, mem_ball, mem_ball, dist_zero_right, dist_eq_norm]
    dsimp [T]
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_comm t,
      mul_lt_mul_iff_right₀ hr]
  have hmap : Measure.map T volume = ENNReal.ofReal (r ^ n)⁻¹ • volume := by
    change Measure.map ((x + ·) ∘ fun y : Point n => r • y) volume = _
    have h₁ : Measurable (x + ·) := measurable_const.add measurable_id
    have h₂ : Measurable (fun y : Point n => r • y) := measurable_id.const_smul r
    rw [← Measure.map_map h₁ h₂, Measure.map_addHaar_smul volume hr.ne',
      Measure.map_smul _ h₁.aemeasurable, map_add_left_eq_self, finrank_euclideanSpace_fin,
      abs_of_pos (inv_pos.mpr (pow_pos hr n))]
  have hc := (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hr n))).ne'
  change eLpNorm (f ∘ T) q _ = _
  rw [← hm.eLpNorm_map_measure, ← hball, ← hm.restrict_map, hmap, Measure.restrict_smul,
    eLpNorm_smul_measure_of_ne_zero hc, smul_eq_mul]

/-- The source term at unit scale has the exact unnormalized Lᵖ factor. -/
theorem scaled_source_norm (hr : 0 < r) (hrR : r ≤ R) (hp : 0 < p)
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (ball x R))) :
    let g := fun y : Point n => r ^ 2 * f (x + r • y)
    MemLp g (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ∧
      eLpNorm g (ENNReal.ofReal p) (volume.restrict (ball 0 1)) =
        ENNReal.ofReal (r ^ (2 - (n : ℝ) / p)) *
          eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball x r)) := by
  intro g
  have heq : eLpNorm g (ENNReal.ofReal p) (volume.restrict (ball 0 1)) =
      ENNReal.ofReal (r ^ (2 - (n : ℝ) / p)) *
        eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball x r)) := by
    change eLpNorm (r ^ 2 • fun y => f (x + r • y)) _ _ = _
    rw [eLpNorm_const_smul, Real.enorm_of_nonneg (sq_nonneg r), eLpNorm_pullback hr,
      one_mul, ← mul_assoc, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofReal hp.le,
      ENNReal.ofReal_rpow_of_pos (inv_pos.mpr (pow_pos hr n)), Real.inv_rpow (pow_pos hr n).le,
      ← Real.rpow_natCast r n, ← Real.rpow_mul hr.le, mul_one_div,
      ← ENNReal.ofReal_mul (sq_nonneg r), Real.rpow_sub hr, Real.rpow_two,
      div_eq_mul_inv (r ^ 2)]
  refine ⟨memLp_iff.mpr ?_, heq⟩
  rw [heq]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (hf.mono_measure (Measure.restrict_mono_set volume (ball_subset_ball hrR))).eLpNorm_lt_top

private theorem eLpNorm_top_pullback (hr : 0 < r) (f : Point n → ℝ) (x : Point n) (t : ℝ) :
    eLpNorm (fun y => f (x + r • y)) ⊤ (volume.restrict (ball 0 t)) =
      eLpNorm f ⊤ (volume.restrict (ball x (t * r))) := by
  rw [eLpNorm_pullback hr]
  simp

/-- Subtracting the physical affine competitor before rescaling preserves the error. -/
theorem eLpNorm_scaled_sub_affine (hr : 0 < r) (u : Point n → ℝ) (x : Point n)
    (a : ℝ) (b : Point n) :
    eLpNorm (fun y => u (x + r • y) - (a + ⟪b, x + r • y⟫)) ⊤
        (volume.restrict (ball 0 1)) =
      eLpNorm (fun z => u z - (a + ⟪b, z⟫)) ⊤ (volume.restrict (ball x r)) := by
  simpa only [one_mul] using eLpNorm_top_pullback hr (fun z => u z - (a + ⟪b, z⟫)) x 1

/-- Pull back and push forward affine competitors on concentric balls. -/
theorem excess_scaled_sub_affine (hr : 0 < r) (u : Point n → ℝ) (x : Point n)
    (a : ℝ) (b : Point n) (t : ℝ) :
    excess (ball 0 t) (fun y => u (x + r • y) - (a + ⟪b, x + r • y⟫)) =
      excess (ball x (t * r)) u := by
  unfold excess
  apply le_antisymm
  · refine le_iInf₂ fun c d => iInf₂_le_of_le (c - a + ⟪d - b, x⟫) (r • (d - b)) ?_
    rw [← eLpNorm_top_pullback hr]
    apply le_of_eq
    congr 1
    funext y
    simp only [inner_add_right, inner_sub_left, real_inner_smul_left, real_inner_smul_right]
    ring
  · refine le_iInf₂ fun c d => iInf₂_le_of_le (a + c - r⁻¹ * ⟪d, x⟫) (b + r⁻¹ • d) ?_
    rw [← eLpNorm_top_pullback hr]
    apply le_of_eq
    congr 1
    funext y
    simp only [inner_add_left, real_inner_smul_left, inner_add_right, real_inner_smul_right,
      mul_inv_cancel_left₀ hr.ne']
    ring

/-- A single unit-ball error controls the change in excess on every smaller ball. -/
theorem excess_le_add_dist {t : ℝ} (ht : t ≤ 1) (w h : Point n → ℝ) :
    excess (ball 0 t) w ≤ excess (ball 0 t) h +
      eLpNorm (w - h) ⊤ (volume.restrict (ball 0 1)) := by
  unfold excess
  simp only [ENNReal.iInf_add]
  refine le_iInf₂ fun a b => iInf₂_le_of_le a b ?_
  have heq : (fun y => w y - (a + ⟪b, y⟫)) = (fun y => h y - (a + ⟪b, y⟫)) + (w - h) := by
    funext y
    rw [Pi.add_apply, Pi.sub_apply]
    ring
  rw [heq]
  exact (eLpNorm_add_le le_top).trans (add_le_add le_rfl
    (eLpNorm_mono_measure _ (Measure.restrict_mono_set volume (ball_subset_ball ht))))

/-- Control the homogeneous replacement by the original function and the same error. -/
theorem eLpNorm_le_add_dist (w h : Point n → ℝ) :
    eLpNorm h ⊤ (volume.restrict (ball 0 1)) ≤
      eLpNorm w ⊤ (volume.restrict (ball 0 1)) +
        eLpNorm (w - h) ⊤ (volume.restrict (ball 0 1)) := by
  simpa only [sub_sub_cancel] using
    (eLpNorm_sub_le (f := w) (g := w - h) (μ := volume.restrict (ball 0 1)) le_top)

end EndpointFN.Endpoint

end
