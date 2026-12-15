module

public import EndpointFN.Foundation.PerronBasic
public import EndpointFN.Frozen.InFamily
import EndpointFN.Foundation.OrdinaryABPRhs
import EndpointFN.Foundation.PucciFamily
import EndpointFN.Foundation.SubsolutionCutoff
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Local L¹ bound for ordinary subsolutions

Maximize the value times the n-th power of the distance to the sphere.
On the resulting smaller ball the ratio of the supremum to the center
value is bounded. Apply ABP there to the positive part of a quadratic
cutoff and estimate the n-th power of the capped source by the L¹ mass.
-/

public section

open Set Metric MeasureTheory
open scoped ENNReal

namespace EndpointFN.Foundation

variable {n : ℕ} {l L A r : ℝ} {F : Sym n → ℝ} {x : Point n} {z : Point n → ℝ}

/-- The weighted maximum produces a ball with controlled oscillation from
above and a lower bound for the product of radius power and center value. -/
theorem exists_ball_of_weighted_max (hn : 0 < n) (hr : 0 < r)
    (hc : ContinuousOn z (closedBall x r)) (hz : 0 < z x) :
    ∃ (y : Point n) (ρ : ℝ), 0 < ρ ∧ closedBall y ρ ⊆ ball x r ∧ 0 < z y ∧
      (∀ t ∈ closedBall y ρ, z t ≤ 2 ^ n * z y) ∧
      r ^ n * z x ≤ 2 ^ n * (ρ ^ n * z y) := by
  let f := fun t => (r - dist t x) ^ n * z t
  have hf : ContinuousOn f (closedBall x r) :=
    ((continuous_const.sub (continuous_id.dist continuous_const)).pow n).continuousOn.mul hc
  have hx := mem_closedBall_self (x := x) hr.le
  obtain ⟨y, hy, hmax⟩ := (isCompact_closedBall x r).exists_isMaxOn ⟨x, hx⟩ hf
  have hxy : r ^ n * z x ≤ (r - dist y x) ^ n * z y := by
    simpa only [f, dist_self, sub_zero] using (show f x ≤ f y from hmax hx)
  have hm := (mul_pos (pow_pos hr n) hz).trans_le hxy
  have hgap : 0 < r - dist y x := by
    refine lt_of_le_of_ne (sub_nonneg.mpr (mem_closedBall.mp hy)) ?_
    intro he
    rw [← he, zero_pow hn.ne', zero_mul] at hm
    exact (lt_irrefl _ hm)
  have hzy := pos_of_mul_pos_right hm (pow_pos hgap n).le
  let ρ := (r - dist y x) / 2
  have hρ := half_pos hgap
  have he : r - dist y x = 2 * ρ := (mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)).symm
  have hd (t) (ht : t ∈ closedBall y ρ) : ρ ≤ r - dist t x := by
    linarith only [dist_triangle t y x, mem_closedBall.mp ht, he]
  have hsub : closedBall y ρ ⊆ ball x r :=
    fun t ht => mem_ball.mpr (sub_pos.mp (hρ.trans_le (hd t ht)))
  rw [he, mul_pow, mul_assoc] at hxy
  refine ⟨y, ρ, hρ, hsub, hzy, ?_, hxy⟩
  intro t ht
  rcases le_or_gt (z t) 0 with ht0 | ht0
  · exact ht0.trans (by positivity)
  apply le_of_mul_le_mul_left _ (pow_pos hρ n)
  have htmax : (r - dist t x) ^ n * z t ≤ (r - dist y x) ^ n * z y :=
    hmax (ball_subset_closedBall (hsub ht))
  rw [he, mul_pow, mul_assoc, mul_left_comm] at htmax
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ.le (hd t ht) n) ht0.le).trans htmax

/-- Cancel the peak value in the powered ABP bound without taking roots. -/
private theorem mean_bound_of_abp_power {K M a N I : ℝ} (hK : 0 < K) (hr : 0 < r) (hM : 0 < M)
    (ha : a * r ^ 2 = A * M) (habp : M / 2 ≤ K * r * N)
    (hpow : M * N ^ n ≤ (L * (2 * a * n)) ^ n * (2 * I)) :
    r ^ n * M ≤ (2 * K * (L * (2 * A * n))) ^ n * 2 * I := by
  have h : r * M ≤ 2 * K * r ^ 2 * N := by
    linarith only [mul_le_mul_of_nonneg_left habp hr.le]
  have he : 2 * K * r ^ 2 * (L * (2 * a * n)) = 2 * K * (L * (2 * A * n)) * M := by
    calc
      _ = 2 * K * (L * (2 * (a * r ^ 2) * n)) := by ring
      _ = _ := by rw [ha]; ring
  apply le_of_mul_le_mul_right _ (pow_pos hM n)
  calc
    r ^ n * M * M ^ n = M * (r * M) ^ n := by rw [mul_pow]; ring
    _ ≤ M * (2 * K * r ^ 2 * N) ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos hr hM).le h n) hM.le
    _ = (2 * K * r ^ 2) ^ n * (M * N ^ n) := by rw [mul_pow, mul_left_comm]
    _ ≤ (2 * K * r ^ 2) ^ n * ((L * (2 * a * n)) ^ n * (2 * I)) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by rw [← mul_assoc, ← mul_pow, he, mul_pow]; ring

/-- If the function is bounded above by A times its positive center value,
the ABP estimate gives the required integral bound directly on the ball. -/
theorem exists_subsolution_mean_bound_of_upper_ratio (hn : 2 ≤ n)
    (hl : 0 < l) (hlL : l ≤ L) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : Sym n → ℝ, in_family l L F →
      ∀ (x : Point n) (r : ℝ) (z : Point n → ℝ), 0 < r →
      ContinuousOn z (closedBall x r) → ordinary_subsolution F (ball x r) z →
      0 < z x → (∀ t ∈ closedBall x r, z t ≤ A * z x) →
      r ^ n * z x ≤ C * ∫ t in ball x r, max (z t) 0 := by
  obtain ⟨K, hK, hest⟩ := exists_ordinary_abp_rhs hn hl hlL
  have hL := hl.trans_le hlL
  refine ⟨(2 * K * (L * (2 * A * n))) ^ n * 2, by positivity, ?_⟩
  intro F hF x r z hr hc hs hz hupper
  let a := A * z x / r ^ 2
  have ha : 0 < a := by unfold a; positivity
  have he : a * r ^ 2 = A * z x := div_mul_cancel₀ _ (by positivity)
  let W := fun t => max (z t + (-a * ‖t - x‖ ^ 2 + -(z x / 2))) 0
  let g := fun t => -(L * (2 * a * n) * min 1 (2 * max (z t) 0 / z x))
  have hW : ContinuousOn W (closedBall x r) := by unfold W; fun_prop
  have hg : ContinuousOn g (closedBall x r) := by unfold g; fun_prop
  have hsub : ordinary_subsolution_rhs F (ball x r) W g :=
    ordinary_subsolution_rhs_quadratic_cutoff hl.le hL.le hF hs x ha.le hz
  have hb (t) (ht : t ∈ sphere x r) : W t ≤ 0 := by
    unfold W
    rw [← dist_eq_norm, mem_sphere.mp ht, neg_mul, he]
    exact max_le (by linarith only [hupper t (sphere_subset_closedBall ht), hz]) le_rfl
  have hcenter : z x / 2 ≤ W x := by
    apply le_trans _ (le_max_left _ _)
    rw [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
    linarith
  have habp := hest F hF x r 0 W g hr hg hW hsub hb x (mem_closedBall_self hr.le)
  rw [zero_add] at habp
  exact mean_bound_of_abp_power hK hr hz he (hcenter.trans habp)
    (capped_source_norm_pow_le (by omega : 0 < n) hc
      (show 0 ≤ L * (2 * a * n) by positivity) hz)

/-- L¹ control at the center for a normalized uniformly elliptic operator,
with no restriction on the sign of the subsolution. -/
theorem exists_subsolution_mean_bound (hn : 2 ≤ n) (hl : 0 < l) (hlL : l ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : Sym n → ℝ, in_family l L F →
      ∀ (x : Point n) (r : ℝ) (z : Point n → ℝ), 0 < r →
      ContinuousOn z (closedBall x r) → ordinary_subsolution F (ball x r) z →
      r ^ n * z x ≤ C * ∫ y in ball x r, max (z y) 0 := by
  obtain ⟨C, hC, hlocal⟩ := exists_subsolution_mean_bound_of_upper_ratio hn hl hlL
    (show 0 < (2 : ℝ) ^ n by positivity)
  refine ⟨2 ^ n * C, by positivity, ?_⟩
  intro F hF x r z hr hc hs
  rcases le_or_gt (z x) 0 with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos (pow_pos hr n).le h).trans
      (mul_nonneg (by positivity) (integral_nonneg fun _ => le_max_right _ _))
  obtain ⟨y, ρ, hρ, hsub, hy, hupper, hxy⟩ :=
    exists_ball_of_weighted_max (by omega : 0 < n) hr hc h
  have hsmall := hlocal F hF y ρ z hρ (hc.mono (hsub.trans ball_subset_closedBall))
    (restrict_ordinary_subsolution hs isOpen_ball (ball_subset_closedBall.trans hsub)) hy hupper
  have hpos : ContinuousOn (fun t => max (z t) 0) (closedBall x r) := hc.sup continuousOn_const
  have hint : IntegrableOn (fun t => max (z t) 0) (ball x r) volume :=
    (hpos.integrableOn_compact (isCompact_closedBall x r)).mono_set ball_subset_closedBall
  have hle : (∫ t in ball y ρ, max (z t) 0) ≤ ∫ t in ball x r, max (z t) 0 :=
    integral_mono_measure (Measure.restrict_mono (ball_subset_closedBall.trans hsub) le_rfl)
      (ae_of_all _ (fun _ => le_max_right _ _)) hint
  rw [mul_assoc]
  exact hxy.trans (mul_le_mul_of_nonneg_left
    (hsmall.trans (mul_le_mul_of_nonneg_left hle hC.le)) (by positivity))

/-- Mean bound for the maximal Pucci subsolution with unnormalized volume. -/
theorem exists_pucci_subsolution_mean_bound (hn : 2 ≤ n) (hl : 0 < l) (hlL : l ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Point n) (r : ℝ) (z : Point n → ℝ), 0 < r →
      ContinuousOn z (closedBall x r) → ordinary_subsolution (pucci L l) (ball x r) z →
      r ^ n * z x ≤ C * ∫ y in ball x r, max (z y) 0 := by
  obtain ⟨C, hC, h⟩ := exists_subsolution_mean_bound hn hl hlL
  exact ⟨C, hC, h _ (in_family_pucci_max hl hlL)⟩

end EndpointFN.Foundation

end
