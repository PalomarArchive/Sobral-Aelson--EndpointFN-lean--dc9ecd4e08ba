module

public import EndpointFN.Frozen.Point
public import EndpointFN.Profile.LogDerivatives
import EndpointFN.Analysis.Gauge
import Mathlib.Tactic.FieldSimp

/-!
# The iterated logarithm at the origin

The first-order remainder tends to zero after division by the radius. On the
ray through any nonzero value of the homogeneous profile the finer quotient
by the power 1+α is unbounded. Only the zero extension is differentiated.
-/

public section

open Set Metric Filter
open scoped Topology RealInnerProductSpace

namespace EndpointFN.Profile

variable {n : ℕ} {α C m : ℝ} {h w : Point n → ℝ}

private theorem extension_gradient (ha : 0 < α) (hC : 0 < C)
    (hb : ∀ x ∈ ball (0 : Point n) 1 \ {0}, |h x| ≤ C * ‖x‖ ^ (1 + α))
    (hw : ∀ x ∈ ball (0 : Point n) 1 \ {0}, w x = h x * Real.log (1 + Real.log (1 / ‖x‖)) ^ m)
    (h0 : w 0 = 0) (hm : 0 < m) : HasGradientAt w 0 0 := by
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have ht := (Analysis.tendsto_rpow_mul_log_pow ha hm zero_lt_one).const_mul C
  rw [mul_zero] at ht
  obtain ⟨δ,hδ,hδc⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (ht.eventually (gt_mem_nhds hc))
  filter_upwards [ball_mem_nhds (0 : Point n) (lt_min zero_lt_one hδ)] with x hx
  simp only [h0, inner_zero_left, sub_zero, Real.norm_eq_abs]
  by_cases hx0 : x = 0
  · simp only [hx0, h0, abs_zero, norm_zero, mul_zero, le_refl]
  have hr := norm_pos_iff.mpr hx0
  obtain ⟨hr1,hrδ⟩ := lt_min_iff.mp (mem_ball_zero_iff.mp hx)
  have hxV : x ∈ ball (0 : Point n) 1 \ {0} := ⟨mem_ball_zero_iff.mpr hr1,hx0⟩
  let b := 1 + Real.log (1 / ‖x‖)
  have hb1 : 1 < b := one_lt_radial_log hr hr1
  have hl := Real.log_pos hb1
  have hc' : C * (‖x‖ ^ α * b ^ m) < c := hδc (show ‖x‖ ∈ Ioo 0 δ from ⟨hr,hrδ⟩)
  rw [hw x hxV, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hl m)]
  calc
    _ ≤ C * ‖x‖ ^ (1 + α) * b ^ m :=
      mul_le_mul (hb x hxV) (Real.rpow_le_rpow hl.le
        (Real.log_le_self (zero_lt_one.trans hb1).le) hm.le)
        (Real.rpow_nonneg hl.le _) (mul_nonneg hC.le (Real.rpow_nonneg hr.le _))
    _ = C * (‖x‖ ^ α * b ^ m) * ‖x‖ := by
      rw [Real.rpow_add hr, Real.rpow_one]
      ring
    _ ≤ c * ‖x‖ := mul_le_mul_of_nonneg_right hc'.le hr.le

private theorem unbounded_on_ray
    (hne : ∃ x ∈ ball (0 : Point n) 1 \ {0}, h x ≠ 0)
    (hhom : ∀ (t : ℝ) (x : Point n), 0 < t → x ∈ ball 0 1 \ {0} → t • x ∈ ball 0 1 \ {0} →
      h (t • x) = t ^ (1 + α) * h x)
    (hw : ∀ x ∈ ball (0 : Point n) 1 \ {0}, w x = h x * Real.log (1 + Real.log (1 / ‖x‖)) ^ m)
    (hm : 0 < m) :
    ∀ M ε : ℝ, 0 < ε → ∃ x ∈ ball (0 : Point n) 1 \ {0}, ‖x‖ < ε ∧
      M < |w x| / ‖x‖ ^ (1 + α) := by
  obtain ⟨y,hy,hy0⟩ := hne
  have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy.2
  have hcoeff : 0 < |h y| / ‖y‖ ^ (1 + α) :=
    div_pos (abs_pos.mpr hy0) (Real.rpow_pos_of_pos hypos _)
  have hlim := ((tendsto_rpow_atTop hm).comp tendsto_iterated_log).const_mul_atTop hcoeff
  intro M ε hε
  obtain ⟨r,hr,hM⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (lt_min zero_lt_one hε))).and
    (hlim.eventually (eventually_gt_atTop M))).exists
  obtain ⟨hr1,hrε⟩ := lt_min_iff.mp hr.2
  let t := r / ‖y‖
  have ht : 0 < t := div_pos hr.1 hypos
  have he : ‖t • y‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, div_mul_cancel₀ _ hypos.ne']
  have hx : t • y ∈ ball (0 : Point n) 1 \ {0} :=
    ⟨mem_ball_zero_iff.mpr (he.trans_lt hr1), norm_pos_iff.mp (he.symm ▸ hr.1)⟩
  refine ⟨t • y,hx,he.trans_lt hrε,lt_of_lt_of_eq hM ?_⟩
  rw [hw _ hx, hhom _ _ ht hy hx, he, abs_mul, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos ht _),
    abs_of_pos (Real.rpow_pos_of_pos (Real.log_pos (one_lt_radial_log hr.1 hr1)) m)]
  dsimp only [Function.comp_apply, t]
  rw [Real.div_rpow hr.1.le hypos.le]
  have hp := Real.rpow_pos_of_pos hr.1 (1 + α)
  field_simp

/-- Logarithmic growth in Proposition 7.1, for arbitrary values of w outside the punctured ball. -/
theorem log_extension (ha : 0 < α) (hne : ∃ x ∈ ball (0 : Point n) 1 \ {0}, h x ≠ 0)
    (hhom : ∀ (t : ℝ) (x : Point n), 0 < t → x ∈ ball 0 1 \ {0} → t • x ∈ ball 0 1 \ {0} →
      h (t • x) = t ^ (1 + α) * h x)
    (hC : 0 < C) (hb : ∀ x ∈ ball (0 : Point n) 1 \ {0}, |h x| ≤ C * ‖x‖ ^ (1 + α))
    (m : ℝ) {w : Point n → ℝ}
    (hw : ∀ x ∈ ball (0 : Point n) 1 \ {0}, w x = h x * Real.log (1 + Real.log (1 / ‖x‖)) ^ m)
    (hm : 0 < m) :
    let w₀ := ({0}ᶜ : Set (Point n)).indicator w
    w₀ 0 = 0 ∧ HasGradientAt w₀ 0 0 ∧
    ∀ M ε : ℝ, 0 < ε → ∃ x ∈ ball (0 : Point n) 1 \ {0}, ‖x‖ < ε ∧
      M < |w₀ x| / ‖x‖ ^ (1 + α) := by
  intro w₀
  have hzero : w₀ 0 = 0 := indicator_of_notMem (by simp) w
  have he : ∀ x ∈ ball (0 : Point n) 1 \ {0},
      w₀ x = h x * Real.log (1 + Real.log (1 / ‖x‖)) ^ m := by
    intro x hx
    exact (indicator_of_mem (show x ∈ ({0}ᶜ : Set (Point n)) from hx.2) w).trans (hw x hx)
  exact ⟨hzero,extension_gradient ha hC hb he hzero hm,unbounded_on_ray hne hhom he hm⟩

end EndpointFN.Profile
end
