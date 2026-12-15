module

public import EndpointFN.Frozen.C1HolderLoc
public import EndpointFN.Frozen.ExpandsAt
import EndpointFN.Foundation.DyadicQuotient
import EndpointFN.Analysis.Dyadic
import EndpointFN.Analysis.GradientGlobal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hölder gradients from symmetric differences

The dyadic quotient estimate gives a tangent plane at every interior point. Comparing
two planes on overlapping balls gives local Hölder control. An ambient essential bound
on the function controls the remaining pairs of points.
-/

public section

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal RealInnerProductSpace

namespace EndpointFN.Foundation

variable {n : ℕ} {u : Point n → ℝ} {x : Point n} {a R K : ℝ}
  {S U : Set (Point n)}

/-- A superlinear second-difference bound yields the actual gradient and an expansion
on every ball up to the given radius. -/
theorem differentiableAt_and_expands_at_of_second_difference
    (ha : 0 < a) (hK : 0 ≤ K) (hR : 0 < R) (hu : ContinuousAt u x)
    (hd : ∀ y ∈ ball x R, ∀ v, ‖v‖ < R →
      |u (y + v) + u (y - v) - 2 * u y| ≤ K * ‖v‖ ^ (1 + a)) :
    DifferentiableAt ℝ u x ∧
      expands_at u (fun r => r ^ a) R ((1 - (2 : ℝ)⁻¹ ^ a)⁻¹ * K) x (gradient u x) := by
  obtain ⟨L, hL⟩ := exists_linear_approximation_of_second_difference ha hK hR hu hd
  let b := (InnerProductSpace.toDual ℝ (Point n)).symm L
  let M := (1 - (2 : ℝ)⁻¹ ^ a)⁻¹ * K
  have hq : (2 : ℝ)⁻¹ ^ a < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) ha
  have hM : 0 ≤ M := mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hq.le)) hK
  have he (y : Point n) (hy : y ∈ ball x R) :
      affineError u x b y ≤ M * dist y x ^ (1 + a) := by
    rw [affineError, InnerProductSpace.toDual_symm_apply, dist_eq_norm]
    have h := hL (y - x) (by rwa [← dist_eq_norm, ← mem_ball])
    rwa [add_sub_cancel] at h
  have hg : HasGradientAt u b x := by
    apply Analysis.gradient_of_pointwise_error (g := fun s => M * s ^ a) hR
    · have ht : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [Real.zero_rpow ha.ne', mul_zero] using
        (ht.rpow_const (p := a) (Or.inr ha.le)).const_mul M
    intro y hy hne
    refine (he y hy).trans_eq ?_
    rw [Real.rpow_add (dist_pos.mpr hne), Real.rpow_one]
    ring
  refine ⟨hg.differentiableAt, ?_⟩
  rw [hg.gradient]
  intro r hr hrR y hy
  refine (he y (ball_subset_ball hrR hy)).trans ?_
  calc
    _ ≤ M * r ^ (1 + a) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg (mem_ball.mp hy).le (by positivity)) hM
    _ = _ := by rw [Real.rpow_add hr, Real.rpow_one, ← mul_assoc]

/-- A uniform expansion on the target set gives a quantitative gradient estimate
for every pair of points, including those farther apart than the expansion radius. -/
theorem gradient_holder_of_power_expansions {M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (hR : 0 < R) (hu : MemLp u ⊤ (volume.restrict U))
    (hball : ∀ x ∈ S, ball x R ⊆ U)
    (he : ∀ x ∈ S, expands_at u (fun r => r ^ a) R M x (gradient u x)) :
    let N := (eLpNorm u ⊤ (volume.restrict U)).toReal
    ∀ x ∈ S, ∀ z ∈ S, ‖gradient u x - gradient u z‖ ≤
      (8 * M + 4 * (N / R + M * R ^ a) / R ^ a) * dist x z ^ a := by
  intro N x hx z hz
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hRa := Real.rpow_pos_of_pos hR a
  have hp := Real.rpow_nonneg (dist_nonneg (x := x) (y := z)) a
  rcases eq_or_ne x z with rfl | hne
  · rw [sub_self, norm_zero, dist_self, Real.zero_rpow ha.ne', mul_zero]
  rcases le_total (dist x z) R with hsmall | hlarge
  · exact (Analysis.norm_sub_le_of_expands_at (he x hx) (he z hz) (dist_pos.mpr hne)
      hsmall).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hp)
  have hbound (y : Point n) (hy : y ∈ S) :
      ‖gradient u y‖ ≤ 2 * (N / R + M * R ^ a) :=
    Analysis.norm_le_of_expands_at hu hR (hball y hy) (he y hy)
  calc
    _ ≤ 4 * (N / R + M * R ^ a) := by
      apply (norm_sub_le _ _).trans
      linarith only [hbound x hx, hbound z hz]
    _ = 4 * (N / R + M * R ^ a) / R ^ a * R ^ a := (div_mul_cancel₀ _ hRa.ne').symm
    _ ≤ _ := mul_le_mul (le_add_of_nonneg_left (by positivity))
      (Real.rpow_le_rpow hR.le hlarge ha.le) hRa.le (by positivity)

/-- A uniform second-difference estimate around a set gives differentiability and a
gradient estimate on the entire set. No convexity of the set is required. -/
theorem gradient_holder_of_second_difference (ha : 0 < a) (hK : 0 ≤ K) (hR : 0 < R)
    (hc : ContinuousOn u U) (hu : MemLp u ⊤ (volume.restrict U))
    (hball : ∀ x ∈ S, ball x R ⊆ U)
    (hd : ∀ x ∈ S, ∀ y ∈ ball x R, ∀ v, ‖v‖ < R →
      |u (y + v) + u (y - v) - 2 * u y| ≤ K * ‖v‖ ^ (1 + a)) :
    let M := (1 - (2 : ℝ)⁻¹ ^ a)⁻¹ * K
    let N := (eLpNorm u ⊤ (volume.restrict U)).toReal
    (∀ x ∈ S, DifferentiableAt ℝ u x) ∧
      ∀ x ∈ S, ∀ z ∈ S, ‖gradient u x - gradient u z‖ ≤
        (8 * M + 4 * (N / R + M * R ^ a) / R ^ a) * dist x z ^ a := by
  have hq : (2 : ℝ)⁻¹ ^ a < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) ha
  have hM := mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hq.le)) hK
  have he (x : Point n) (hx : x ∈ S) :=
    differentiableAt_and_expands_at_of_second_difference ha hK hR
      (hc.continuousAt (mem_of_superset (ball_mem_nhds x hR) (hball x hx))) (hd x hx)
  exact ⟨fun x hx => (he x hx).1,
    gradient_holder_of_power_expansions ha hM hR hu hball fun x hx => (he x hx).2⟩

/-- For any fixed pair of concentric subballs the constant is independent of the function
and the dimension. Taking the radii `1/2` and `3/4` gives the estimate for affine excess. -/
theorem exists_gradient_holder_on_ball_of_second_difference {s t ρ : ℝ}
    (ha : 0 < a) (hK : 0 ≤ K) (hst : s < t) (ht : t ≤ 1) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (u : Point n → ℝ),
      ContinuousOn u (ball 0 1) → MemLp u ⊤ (volume.restrict (ball 0 1)) →
      (∀ y ∈ ball 0 t, ∀ v, ‖v‖ < ρ →
        |u (y + v) + u (y - v) - 2 * u y| ≤
          K * (eLpNorm u ⊤ (volume.restrict (ball 0 1))).toReal * ‖v‖ ^ (1 + a)) →
      (∀ x ∈ ball 0 s, DifferentiableAt ℝ u x) ∧
        ∀ x ∈ ball 0 s, ∀ z ∈ ball 0 s, ‖gradient u x - gradient u z‖ ≤
          C * (eLpNorm u ⊤ (volume.restrict (ball 0 1))).toReal * dist x z ^ a := by
  let R := min ρ (t - s)
  let M := (1 - (2 : ℝ)⁻¹ ^ a)⁻¹ * K
  have hR : 0 < R := lt_min hρ (sub_pos.mpr hst)
  have hq : (2 : ℝ)⁻¹ ^ a < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) ha
  have hM : 0 ≤ M := mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hq.le)) hK
  refine ⟨8 * M + 4 * (1 / R + M * R ^ a) / R ^ a, by positivity, ?_⟩
  intro n u hc hu hd
  let N := (eLpNorm u ⊤ (volume.restrict (ball 0 1))).toReal
  have hsub (x : Point n) (hx : x ∈ ball 0 s) : ball x R ⊆ ball 0 t :=
    ball_subset_ball' ((add_le_add (min_le_right _ _) (mem_ball.mp hx).le).trans_eq
      (sub_add_cancel t s))
  obtain ⟨hdiff, hgrad⟩ := gradient_holder_of_second_difference ha
    (mul_nonneg hK (show 0 ≤ N from ENNReal.toReal_nonneg)) hR hc hu
    (fun x hx => (hsub x hx).trans (ball_subset_ball ht))
    (fun x hx y hy v hv => hd y (hsub x hx hy) v (hv.trans_le (min_le_left _ _)))
  refine ⟨hdiff, fun x hx z hz => (hgrad x hx z hz).trans_eq ?_⟩
  dsimp only [M, N]
  ring

/-- Second-difference control on each interior subball yields local Hölder continuity
of the gradient, even if the constants and admissible steps depend on the subball. -/
theorem c1_holder_loc_of_second_difference (ha : 0 < a) (hc : ContinuousOn u (ball 0 1))
    (hu : MemLp u ⊤ (volume.restrict (ball 0 1)))
    (hd : ∀ t : ℝ, 0 < t → t < 1 → ∃ ρ K : ℝ, 0 < ρ ∧ 0 ≤ K ∧
      ∀ y ∈ ball 0 t, ∀ v, ‖v‖ < ρ →
        |u (y + v) + u (y - v) - 2 * u y| ≤ K * ‖v‖ ^ (1 + a)) :
    c1_holder_loc (ball 0 1) u a := by
  have hlocal (S : Set (Point n)) (hS : inside S (ball 0 1)) :
      (∀ x ∈ S, DifferentiableAt ℝ u x) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ S, ∀ z ∈ S,
        ‖gradient u x - gradient u z‖ ≤ M * dist x z ^ a := by
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ hx => hx.elim, 0, le_rfl, fun _ hx => hx.elim⟩
    obtain ⟨p, hp, hmax⟩ := hS.1.exists_isMaxOn hne.closure
      (continuous_id.dist (continuous_const (y := (0 : Point n)))).continuousOn
    obtain ⟨t, hpt, ht⟩ := exists_between (mem_ball.mp (hS.2 hp))
    obtain ⟨ρ, K, hρ, hK, hstep⟩ := hd t (dist_nonneg.trans_lt hpt) ht
    let R := min ρ (t - dist p 0)
    have hR : 0 < R := lt_min hρ (sub_pos.mpr hpt)
    have hsub (x : Point n) (hx : x ∈ S) : ball x R ⊆ ball 0 t := by
      have hx' : dist x 0 ≤ dist p 0 := hmax (subset_closure hx)
      exact ball_subset_ball' ((add_le_add (min_le_right _ _) hx').trans_eq (sub_add_cancel _ _))
    obtain ⟨hdiff, hgrad⟩ := gradient_holder_of_second_difference ha hK hR hc hu
      (fun x hx => (hsub x hx).trans (ball_subset_ball ht.le))
      (fun x hx y hy v hv => hstep y (hsub x hx hy) v (hv.trans_le (min_le_left _ _)))
    have hq : (2 : ℝ)⁻¹ ^ a < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) ha
    have hM := mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hq.le)) hK
    exact ⟨hdiff, _, by positivity, hgrad⟩
  refine ⟨fun x hx => ?_, fun S hS => (hlocal S hS).2⟩
  have hs : inside {x} (ball 0 1) := by
    rw [inside, closure_singleton]
    exact ⟨isCompact_singleton, singleton_subset_iff.mpr hx⟩
  exact (hlocal {x} hs).1 x (mem_singleton x)

end EndpointFN.Foundation

end
