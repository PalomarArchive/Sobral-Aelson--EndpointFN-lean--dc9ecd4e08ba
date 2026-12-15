module

public import EndpointFN.Frozen.AffineError
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import EndpointFN.Analysis.Gradient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Dyadic reconstruction of an affine expansion

A pointwise estimate with a possibly different slope on every dyadic ball
gives one slope on all balls. We use the same sequence argument for §§4 and 5.
-/

public section
open Set Filter Metric
open scoped RealInnerProductSpace Topology

namespace EndpointFN.Analysis

variable {n : ℕ} {u : Point n → ℝ} {y : Point n}

/-- The two slopes are tested on the smaller of the concentric balls. -/
private theorem consecutive_slopes {d e A B : ℝ} {p q : Point n}
    (he : 0 < e) (hed : e ≤ d)
    (hp : ∀ x ∈ ball y d, affineError u y p x ≤ A)
    (hq : ∀ x ∈ ball y e, affineError u y q x ≤ B) :
    dist p q * e ≤ 2 * (A + B) := by
  rw [dist_eq_norm]
  apply norm_mul_radius_le_of_affine_bound (y := y) 0 he
  intro x hx
  rw [zero_add, inner_sub_left]
  apply (abs_sub_le _ (u x - u y) _).trans
  rw [abs_sub_comm ⟪p, x - y⟫]
  exact add_le_add (hp x (ball_subset_ball hed hx)) (hq x hx)

/-- Summable slope increments give a limit and a quantitative bound on each tail. -/
private theorem limit_of_slope_bounds {K C : ℝ} (hC : 0 ≤ C)
    (p : ℕ → Point n) (F : ℕ → ℝ)
    (hstep : ∀ j, dist (p j) (p (j+1)) ≤ C * F j)
    (htail : ∀ j, Summable (fun k => F (j+k)) ∧ tsum (fun k => F (j+k)) ≤ K * F j) :
    ∃ b : Point n, ∀ j, dist (p j) b ≤ C * (K * F j) := by
  have hsum : Summable F := by simpa only [zero_add] using (htail 0).1
  have htot := hsum.mul_left C
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_dist_le_of_summable _ hstep htot)
  refine ⟨b, fun j => ?_⟩
  apply (dist_le_tsum_of_dist_le_of_tendsto _ hstep htot hb j).trans
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (htail j).2 hC

private theorem replace_slope {r A B : ℝ} {x p b : Point n}
    (hx : x ∈ ball y r) (h : affineError u y p x ≤ A) (hp : dist p b ≤ B) :
    affineError u y b x ≤ A + B * r := by
  unfold affineError
  apply (abs_sub_le _ ⟪p, x - y⟫ _).trans
  rw [← inner_sub_left]
  apply add_le_add h
  apply (abs_real_inner_le_norm _ _).trans
  rw [← dist_eq_norm, ← dist_eq_norm]
  exact mul_le_mul hp (mem_ball.mp hx).le dist_nonneg (dist_nonneg.trans hp)

/-- Error bounds at the dyadic radii, using a common limiting slope. -/
theorem dyadic_limit {R K L : ℝ} (hR : 0 < R) (hK : 1 ≤ K) (hL : 0 ≤ L)
    (p : ℕ → Point n) (F : ℕ → ℝ) (hF : ∀ j, 0 ≤ F j)
    (hgrowth : ∀ j, F (j+1) ≤ K * F j)
    (htail : ∀ j, Summable (fun k => F (j+k)) ∧ tsum (fun k => F (j+k)) ≤ K * F j)
    (hp : ∀ j, ∀ x ∈ ball y (R / 2 ^ j),
      affineError u y (p j) x ≤ L * (R / 2 ^ j) * F j) :
    ∃ b : Point n, ∀ j : ℕ, ∀ x ∈ ball y (R / 2 ^ j),
      affineError u y b x ≤ (1 + 4 * (1 + K) * K) * L * (R / 2 ^ j) * F j := by
  let d (j : ℕ) := R / 2 ^ j
  have hd (j) : 0 < d j := div_pos hR (pow_pos zero_lt_two _)
  have hd' (j) : d (j+1) = d j / 2 := by
    simp only [d, pow_succ, div_mul_eq_div_div]
  let C := 4 * (1 + K) * L
  have hK₀ := zero_lt_one.trans_le hK
  have hC : 0 ≤ C := by unfold C; positivity
  have hstep (j) : dist (p j) (p (j+1)) ≤ C * F j := by
    have he : d (j+1) ≤ d j := (hd' j).le.trans (half_le_self (hd j).le)
    have h := consecutive_slopes (hd _) he (hp j) (hp (j+1))
    have h' := mul_le_mul (mul_le_mul_of_nonneg_left he hL)
      (hgrowth j) (hF _) (mul_nonneg hL (hd j).le)
    apply le_of_mul_le_mul_right _ (hd (j+1))
    apply h.trans
    calc
      _ ≤ 2 * (L * d j * F j + L * d j * (K * F j)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl h') zero_le_two
      _ = C * F j * d (j+1) := by rw [hd']; unfold C; ring
  obtain ⟨b,hb⟩ := limit_of_slope_bounds hC p F hstep htail
  refine ⟨b, fun j x hx => ?_⟩
  apply (replace_slope hx (hp j x hx) (hb j)).trans
  exact le_of_eq (by unfold C; ring)

/-- Pass to an arbitrary positive radius using the upper dyadic neighbor.
The weight itself is nonincreasing, but the full gauge need not be. -/
theorem dyadic_interpolation {R a M : ℝ} {W : ℝ → ℝ} {b : Point n}
    (hR : 0 < R) (ha : 0 < a) (hM : 0 ≤ M)
    (hW : ∀ s ∈ Ioc 0 R, 0 < W s) (hw : AntitoneOn W (Ioc 0 R))
    (h : ∀ j : ℕ, ∀ x ∈ ball y (R / 2 ^ j),
      affineError u y b x ≤ M * (R / 2 ^ j) ^ (1 + a) * W (R / 2 ^ j)) :
    ∀ s ∈ Ioc 0 R, ∀ x ∈ ball y s,
      affineError u y b x ≤ (M * 2 ^ (1 + a)) * s ^ (1 + a) * W s := by
  intro s hs x hx
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near ((one_le_div hs.1).mpr hs.2) one_lt_two
  have hp := pow_pos (zero_lt_two : (0 : ℝ) < 2) j
  have hsd : s ≤ R / 2 ^ j := (le_div_iff₀ hp).mpr
    (by rw [mul_comm]; exact (le_div_iff₀ hs.1).mp hj)
  have hd : R / 2 ^ j ≤ R :=
    div_le_self hR.le (one_le_pow₀ (n := j) one_le_two)
  have hd' : R / 2 ^ j ≤ 2 * s := by
    apply (div_le_iff₀ hp).mpr
    rw [pow_succ] at hj'
    exact ((div_lt_iff₀ hs.1).mp hj').le.trans (le_of_eq (by ring))
  have hw' := hw hs ⟨hs.1.trans_le hsd, hd⟩ hsd
  have hp' := Real.rpow_le_rpow (hs.1.le.trans hsd) hd' (add_pos zero_lt_one ha).le
  have hp₀ := Real.rpow_nonneg (mul_nonneg zero_le_two hs.1.le) (1 + a)
  apply (h j x (ball_subset_ball hsd hx)).trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hp' hM) hw'
    (hW _ ⟨hs.1.trans_le hsd,hd⟩).le (mul_nonneg hM hp₀)).trans
  rw [Real.mul_rpow zero_le_two hs.1.le, ← mul_assoc]

/-- Remove the open-ball slack by taking the radius down to a positive distance. -/
theorem pointwise_of_ball_error {R : ℝ} {g : ℝ → ℝ} {b x : Point n}
    (hc : ContinuousOn g (Ioc 0 R))
    (h : ∀ s ∈ Ioc 0 R, ∀ z ∈ ball y s, affineError u y b z ≤ g s)
    (hx : x ∈ ball y R) (hne : x ≠ y) :
    affineError u y b x ≤ g (dist x y) := by
  have hd := dist_pos.mpr hne
  have hr := mem_ball.mp hx
  have hg : Tendsto g (𝓝[>] (dist x y)) (𝓝 (g (dist x y))) := by
    apply (hc _ ⟨hd,hr.le⟩).tendsto.mono_left
    exact nhdsWithin_le_iff.mpr (mem_of_superset (Ioc_mem_nhdsGT hr)
      (fun t ht => ⟨hd.trans ht.1, ht.2⟩))
  apply ge_of_tendsto hg
  filter_upwards [Ioc_mem_nhdsGT hr] with s hs
  exact h s ⟨hd.trans hs.1,hs.2⟩ x (mem_ball.mpr hs.1)

/-- A decaying first-order remainder identifies the ambient gradient. -/
theorem gradient_of_pointwise_error {R : ℝ} {g : ℝ → ℝ} {b : Point n}
    (hR : 0 < R) (hz : Tendsto g (𝓝[>] 0) (𝓝 0))
    (h : ∀ x ∈ ball y R, x ≠ y → affineError u y b x ≤ g (dist x y) * dist x y) :
    HasGradientAt u b y := by
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ,hδ,hg⟩ := (nhdsGT_basis_of_exists_gt (exists_gt (0 : ℝ))).mem_iff.mp
    (hz (gt_mem_nhds hε))
  filter_upwards [ball_mem_nhds y hR, ball_mem_nhds y hδ] with x hx hx'
  rw [Real.norm_eq_abs, ← dist_eq_norm]
  by_cases he : x = y
  · subst x
    simp only [sub_self, inner_zero_right, abs_zero, dist_self, mul_zero, le_refl]
  have hh : g (dist x y) < ε := hg ⟨dist_pos.mpr he, mem_ball.mp hx'⟩
  exact (h x hx he).trans (mul_le_mul_of_nonneg_right hh.le dist_nonneg)

end EndpointFN.Analysis

end
