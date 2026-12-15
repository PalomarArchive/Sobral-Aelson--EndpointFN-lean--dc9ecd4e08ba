module

public import EndpointFN.Foundation.ApertureSet
public import EndpointFN.Foundation.PerronBasic
public import EndpointFN.Foundation.Subgrad
import EndpointFN.Foundation.ApertureJacobian
import EndpointFN.Foundation.ApertureGeometry
import EndpointFN.Foundation.SemiconvexJet
import EndpointFN.Foundation.PeanoSign
import EndpointFN.Foundation.ContactVolume
import EndpointFN.Foundation.PucciFamily
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Area of the slope image at two openings -/

public section

open Set Filter MeasureTheory Metric PLaplacian
open scoped Topology RealInnerProductSpace NNReal ENNReal

namespace EndpointFN.Foundation

variable {n : ℕ} {l L a b c r : ℝ} {q : Point n → ℝ} {x : Point n}

theorem aperture_det_ae (hn : 0 < n) (hl : 0 < l) (hlL : l ≤ L)
    (hr : 0 < r) (hq : ConvexOn ℝ univ q) (hc : 0 ≤ c)
    (hu : ordinary_subsolution (pucci L l) (ball x (2*r)) (fun y => q y - c*‖y‖^2))
    (hb : 0 ≤ b) (hba : b ≤ a) (D : ℝ) :
    let u := fun y => q y - c*‖y‖^2
    let P := fun y => subgradSel q y - (2*c) • y
    let Q := fun y => P y - a • y
    ∀ᵐ y ∂(volume : Measure (Point n)),
      y ∈ upper_contacts u (closedBall x (2*r)) (closedBall x r) b D 0 →
      DifferentiableAt ℝ Q y ∧ |(fderiv ℝ Q y).det| ≤ (a + (L/l)*b)^n := by
  intro u P Q
  filter_upwards [ae_semiconvex_jet hq c] with y hj
  obtain ⟨A,hd,hA,hjet⟩ := hj
  rintro ⟨hy,p,_,hs⟩
  have hy' := closedBall_subset_ball (by linarith : r < 2*r) hy
  have he : P y = p := slope_at_upper_contact hc hb (closedBall_mem_nhds_of_mem hy')
    (fun z _ => semiconvex_lower_support hq c y z) hs
  have hder : HasFDerivAt Q (A - a • ContinuousLinearMap.id ℝ (Point n)) y :=
    hd.sub ((hasFDerivAt_id y).const_smul a)
  refine ⟨hder.differentiableAt,?_⟩
  rw [hder.fderiv]
  have hF := (in_family_pucci_max (n := n) hl hlL).1
  have hsign := peano_subsolution_sign hF.1 hu hy' (P y) hA (by
    intro ε hε
    exact (hjet ε hε).mono fun _ h => (abs_le.mp h).2)
  refine aperture_det_le hn hl hb hba hA hF hsign ?_
  let B := b • ContinuousLinearMap.id ℝ (Point n)
  let w := fun z => (b/2) * ‖z-y‖^2
  have hw : ∀ ε > 0, ∀ᶠ z in 𝓝 y, |w z - w y - ⟪(0 : Point n),z-y⟫ -
      (1/2 : ℝ) * ⟪B (z-y),z-y⟫| ≤ ε * ‖z-y‖ ^ 2 := by
    intro ε hε
    refine Eventually.of_forall fun z => ?_
    change |w z - w y - ⟪(0 : Point n),z-y⟫ -
      (1/2 : ℝ) * ⟪b • (z-y),z-y⟫| ≤ _
    unfold w
    rw [inner_zero_left,real_inner_smul_left,real_inner_self_eq_norm_sq,sub_self,
      norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,sub_zero,
      show b/2*‖z-y‖^2 - 1/2*(b*‖z-y‖^2) = 0 by ring,abs_zero]
    positivity
  have hh : ∀ᶠ z in 𝓝 y, u z - w z ≤ u y - w y + ⟪P y-0,z-y⟫ := by
    filter_upwards [isOpen_ball.eventually_mem hy'] with z hz
    rw [sub_zero,he]
    unfold w
    rw [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero]
    linarith only [hs z (ball_subset_closedBall hz)]
  intro v
  have hv := peano_order_of_affine_contact hjet hw hh v
  change ⟪A v,v⟫ ≤ ⟪b • v,v⟫ at hv
  rwa [real_inner_smul_left,real_inner_self_eq_norm_sq] at hv

private theorem volume_slope_image {T : Set (Point n)} {Q : Point n → Point n}
    {d : ℝ} {K : ℝ≥0} (ht : MeasurableSet T) (hlip : LipschitzOnWith K Q T)
    (hd : ∀ᵐ y ∂(volume : Measure (Point n)), y ∈ T →
      DifferentiableAt ℝ Q y ∧ |(fderiv ℝ Q y).det| ≤ d) :
    volume (Set.image Q T) ≤ ENNReal.ofReal d * volume T := by
  have h := volume_image_le_lintegral_of_ae_det_le (F := fun _ => d)
    ht ht Subset.rfl hlip (ae_restrict_of_ae hd)
  simpa only [setLIntegral_const] using h

theorem volume_slope_image_split {T S : Set (Point n)} {Q : Point n → Point n}
    {d e : ℝ} {K : ℝ≥0} {z : Point n} {R : ℝ}
    (hT : IsCompact T) (hS : IsCompact S) (hts : T ⊆ S)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hlip : LipschitzOnWith K Q S)
    (hcov : ball z R ⊆ Set.image Q S)
    (hdT : ∀ᵐ y ∂(volume : Measure (Point n)), y ∈ T →
      DifferentiableAt ℝ Q y ∧ |(fderiv ℝ Q y).det| ≤ d)
    (hdS : ∀ᵐ y ∂(volume : Measure (Point n)), y ∈ S →
      DifferentiableAt ℝ Q y ∧ |(fderiv ℝ Q y).det| ≤ e) :
    volume.real (ball z R) ≤ d * volume.real T + e * (volume.real S - volume.real T) := by
  have hvol : volume (ball z R) ≤ ENNReal.ofReal d * volume T +
      ENNReal.ofReal e * volume (S \ T) := by
    refine (measure_mono hcov).trans ?_
    have hi : Set.image Q S = Set.image Q T ∪ Set.image Q (S \ T) := by
      rw [← Set.image_union,union_sdiff_cancel hts]
    rw [hi]
    refine (measure_union_le _ _).trans (add_le_add
      (volume_slope_image hT.measurableSet (hlip.mono hts) hdT)
      (volume_slope_image (hS.measurableSet.diff hT.measurableSet)
        (hlip.mono sdiff_subset) ?_))
    filter_upwards [hdS] with y hy
    exact fun h => hy h.1
  have hft := (hT.measure_lt_top (μ := volume)).ne
  have hfs := (hS.measure_lt_top (μ := volume)).ne
  have hfd := (measure_mono (μ := volume) (sdiff_subset (s := S) (t := T))).trans_lt
    (hS.measure_lt_top (μ := volume))
  have ht := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hft (a := ENNReal.ofReal d)
  have hs := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfd.ne (a := ENNReal.ofReal e)
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ht,hs⟩) hvol
  rw [ENNReal.toReal_add ht hs, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hd, ENNReal.toReal_ofReal he, measure_sdiff hts
    hT.measurableSet.nullMeasurableSet hft,
    ENNReal.toReal_sub_of_le (measure_mono hts) hfs] at hreal
  exact hreal

end EndpointFN.Foundation
end
