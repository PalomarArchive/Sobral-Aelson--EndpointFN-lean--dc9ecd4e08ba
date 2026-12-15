module

public import EndpointFN.Foundation.ContactSet
import EndpointFN.Analysis.Excess
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Volume estimates for upper affine contacts

The area inequality is applied off a measurable null set. Lipschitz control of the
slope map on the contact set alone suffices to discard the exceptional image, by
comparison of Lebesgue volume and Hausdorff measure in the ambient dimension.
-/

public section

open Set Metric MeasureTheory
open scoped RealInnerProductSpace NNReal ENNReal

namespace EndpointFN.Foundation

variable {n : ℕ} {x : Point n} {W G : Point n → ℝ} {P : Point n → Point n}
  {U S : Set (Point n)} {L : ℝ≥0} {r A b k : ℝ}

/-- Lipschitz maps on subsets of a Euclidean space preserve volume-null sets. -/
theorem volume_image_eq_zero_of_lipschitzOnWith
    (hlip : LipschitzOnWith L P S) (hS : volume S = 0) : volume (Set.image P S) = 0 := by
  let μ : Measure (Point n) := Measure.hausdorffMeasure (Module.finrank ℝ (Point n))
  have hμ : μ S = 0 := Measure.absolutelyContinuous_isAddHaarMeasure μ volume hS
  apply Measure.absolutelyContinuous_isAddHaarMeasure volume μ
  have h := hlip.hausdorffMeasure_image_le (Nat.cast_nonneg (Module.finrank ℝ (Point n)))
  rw [hμ, mul_zero] at h
  exact le_antisymm h bot_le

/-- A determinant bound almost everywhere on a measurable subset is enough if the
map is Lipschitz there. Neither global Lipschitz control nor injectivity is needed. -/
theorem volume_image_le_lintegral_of_ae_det_le {F : Point n → ℝ}
    (hU : MeasurableSet U) (hS : MeasurableSet S) (hsub : S ⊆ U)
    (hlip : LipschitzOnWith L P S)
    (hd : ∀ᵐ y ∂volume.restrict U, y ∈ S →
      DifferentiableAt ℝ P y ∧ |(fderiv ℝ P y).det| ≤ F y) :
    volume (Set.image P S) ≤ ∫⁻ y in U, ENNReal.ofReal (F y) := by
  obtain ⟨E, hE, hEm, hEn⟩ := exists_measurable_superset_of_null
    (ae_iff.mp ((ae_restrict_iff' hU).mp hd))
  have hgood (y : Point n) (hy : y ∈ S \ E) :
      DifferentiableAt ℝ P y ∧ |(fderiv ℝ P y).det| ≤ F y :=
    (not_not.mp (mt (hE (a := y)) hy.2)) (hsub hy.1) hy.1
  have hnull : volume (Set.image P (S ∩ E)) = 0 :=
    volume_image_eq_zero_of_lipschitzOnWith (hlip.mono inter_subset_left)
      (measure_mono_null inter_subset_right hEn)
  have hm := hS.diff hEm
  calc
    volume (Set.image P S) ≤ volume (Set.image P (S \ E)) := by
      have h := measure_union_le (μ := volume) (Set.image P (S \ E)) (Set.image P (S ∩ E))
      rwa [hnull, add_zero, ← Set.image_union, sdiff_union_inter] at h
    _ ≤ ∫⁻ y in S \ E, ENNReal.ofReal |(fderiv ℝ P y).det| :=
      addHaar_image_le_lintegral_abs_det_fderiv volume hm
        (fun y hy => (hgood y hy).1.hasFDerivAt.hasFDerivWithinAt)
    _ ≤ ∫⁻ y in S \ E, ENNReal.ofReal (F y) :=
      setLIntegral_mono' hm (fun y hy => ENNReal.ofReal_le_ofReal (hgood y hy).2)
    _ ≤ _ := lintegral_mono_set (sdiff_subset.trans hsub)

/-- The determinant majorant gives the exact `n`th power of an unnormalized norm. -/
theorem volume_image_le_eLpNorm_pow_of_ae_det_le (hn : 0 < n) (hk : 0 ≤ k)
    (hU : MeasurableSet U) (hS : MeasurableSet S) (hsub : S ⊆ U)
    (hlip : LipschitzOnWith L P S) (hG : ContinuousOn G U)
    (hd : ∀ᵐ y ∂volume.restrict U, y ∈ S →
      DifferentiableAt ℝ P y ∧ |(fderiv ℝ P y).det| ≤ (k * max (G y) 0) ^ n) :
    volume (Set.image P S) ≤ (ENNReal.ofReal k *
      eLpNorm (fun y => max (G y) 0) (ENNReal.ofReal (n : ℝ)) (volume.restrict U)) ^ n := by
  have hcont : ContinuousOn (fun y => max (G y) 0) U := hG.sup continuousOn_const
  have hnorm := eLpNorm_nnreal_pow_eq_lintegral (p := (n : ℝ≥0))
    (Nat.cast_ne_zero.mpr hn.ne') (hcont.aestronglyMeasurable (μ := volume) hU)
  simp only [ENNReal.coe_natCast, NNReal.coe_natCast, ENNReal.rpow_natCast] at hnorm
  refine (volume_image_le_lintegral_of_ae_det_le (F := fun y => (k * max (G y) 0) ^ n)
    hU hS hsub hlip hd).trans_eq ?_
  rw [mul_pow, ENNReal.ofReal_natCast, hnorm, ← lintegral_const_mul' _ _
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  apply lintegral_congr
  intro y
  have hy : 0 ≤ max (G y) 0 := le_max_right _ _
  rw [ENNReal.ofReal_pow (mul_nonneg hk hy), ENNReal.ofReal_mul hk, mul_pow,
    Real.enorm_eq_ofReal_abs, abs_of_nonneg hy]

/-- Take the dimension root of the volume bound, retaining the unit-ball factor. -/
theorem contact_radius_le_of_ae_det_le {D : ℝ} (hn : 0 < n) (hk : 0 ≤ k)
    (hr : 0 < r) (hD : 0 < D) (hS : MeasurableSet S) (hsub : S ⊆ ball x r)
    (hcover : ball 0 D ⊆ Set.image P S) (hlip : LipschitzOnWith L P S)
    (hG : ContinuousOn G (closedBall x r))
    (hd : ∀ᵐ y ∂volume.restrict (ball x r), y ∈ S →
      DifferentiableAt ℝ P y ∧ |(fderiv ℝ P y).det| ≤ (k * max (G y) 0) ^ n) :
    D * (volume (ball (0 : Point n) 1)).toReal ^ (n : ℝ)⁻¹ ≤
      k * (eLpNorm (fun y => max (G y) 0) (ENNReal.ofReal (n : ℝ))
        (volume.restrict (ball x r))).toReal := by
  have hvol := (measure_mono hcover).trans
    (volume_image_le_eLpNorm_pow_of_ae_det_le hn hk measurableSet_ball hS hsub hlip
      (hG.mono ball_subset_closedBall) hd)
  have hdim : Module.finrank ℝ (Point n) = n :=
    finrank_euclideanSpace.trans (Fintype.card_fin n)
  rw [Measure.addHaar_ball_of_pos volume _ hD, hdim] at hvol
  have : IsFiniteMeasure (volume.restrict (ball x r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hmem : MemLp (fun y => max (G y) 0) (ENNReal.ofReal (n : ℝ))
      (volume.restrict (ball x r)) :=
    (Analysis.memLp_top_ball hr (hG.sup continuousOn_const)).mono_exponent le_top
  have hreal := ENNReal.toReal_mono
    (ENNReal.pow_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmem.eLpNorm_ne_top)) hvol
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hD.le n),
    ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofReal hk] at hreal
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hn.ne').mp
  rwa [mul_pow D, Real.rpow_inv_natCast_pow ENNReal.toReal_nonneg hn.ne']

/-- A bound at the center under a quadratic lower support and a determinant
estimate at almost every upper contact. The constant is independent of the
quadratic coefficient and of the Lipschitz constant on the contact set. -/
theorem exists_contact_bound (hn : 0 < n) (hr : 0 < r) (hk : 0 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Point n) (W : Point n → ℝ) (P : Point n → Point n)
      (A b : ℝ) (G : Point n → ℝ),
      0 ≤ A → ContinuousOn W (closedBall x r) →
      (∀ y ∈ closedBall x r, ∀ z ∈ closedBall x r,
        W y + ⟪P y, z - y⟫ - A * ‖z - y‖ ^ 2 ≤ W z) →
      (∀ y ∈ sphere x r, W y ≤ b) → ContinuousOn G (closedBall x r) →
      (∀ᵐ y ∂volume.restrict (ball x r),
        (∀ z ∈ closedBall x r, W z ≤ W y + ⟪P y, z - y⟫) →
          DifferentiableAt ℝ P y ∧ |(fderiv ℝ P y).det| ≤ (k * max (G y) 0) ^ n) →
      W x ≤ b + C * (eLpNorm (fun y => max (G y) 0) (ENNReal.ofReal (n : ℝ))
        (volume.restrict (ball x r))).toReal := by
  let V := (volume (ball (0 : Point n) 1)).toReal ^ (n : ℝ)⁻¹
  have hV : 0 < V := Real.rpow_pos_of_pos
    (ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne) _
  let C := max 1 (2 * r * k / V)
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro x W P A b G hA hc hl hb hG hd
  rcases le_or_gt (W x) b with h | hm
  · exact h.trans (le_add_of_nonneg_right (mul_nonneg hC.le ENNReal.toReal_nonneg))
  obtain ⟨S, _, hS, hsub, hu, hcover, L, hlip⟩ :=
    exists_compact_upper_contact_set hr hA hc hl hb hm
  let N := (eLpNorm (fun y => max (G y) 0) (ENNReal.ofReal (n : ℝ))
    (volume.restrict (ball x r))).toReal
  have hr' := mul_pos zero_lt_two hr
  have hrad : (W x - b) / (2 * r) * V ≤ k * N :=
    contact_radius_le_of_ae_det_le hn hk hr (div_pos (sub_pos.mpr hm) hr')
      hS hsub hcover hlip hG (hd.mono fun y hy hyS => hy (hu y hyS))
  apply sub_le_iff_le_add'.mp
  calc
    W x - b ≤ (k * N / V) * (2 * r) :=
      (div_le_iff₀ hr').mp ((le_div_iff₀ hV).mpr hrad)
    _ = 2 * r * k / V * N := by ring
    _ ≤ C * N := mul_le_mul_of_nonneg_right (le_max_right _ _) ENNReal.toReal_nonneg

end EndpointFN.Foundation

end
