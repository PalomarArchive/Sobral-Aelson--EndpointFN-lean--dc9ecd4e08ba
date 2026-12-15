module

public import EndpointFN.Foundation.ContactScale
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Tactic.Choose

/-! # Quadratic contact bounds at a selected scale

The upper bound on each concentric ball is evaluated at the length of
the increment. The corresponding slope may be chosen independently at
each point since the subsequent weak derivative argument recovers its
measurability from difference quotients.
-/

public section

open Set Filter MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace

namespace EndpointFN.Foundation

variable {p q A δ C : ℝ}

/-- Combine a lower supporting paraboloid and centered upper estimates
into a two-sided quadratic bound for increments. -/
theorem quadratic_bound_of_ball_estimates {n : ℕ} {M : ℝ} {u : Point n → ℝ} {x : Point n}
    (hC : 1 ≤ C) (hM : 0 < M) (hx : u x = 0)
    (hlo : ∀ y ∈ ball x 2, -(M / 2) * ‖y - x‖ ^ 2 ≤ u y)
    (hhi : ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ y ∈ closedBall x r, u y ≤ C * M * r ^ 2)
    (z : Point n) (hz : ‖z‖ < 1) :
    |u (x + z)| ≤ C * M * ‖z‖ ^ 2 := by
  by_cases h : z = 0
  · simp [h, hx]
  have he : dist (x + z) x = ‖z‖ := by rw [dist_eq_norm, add_sub_cancel_left]
  have hy : x + z ∈ ball x 2 := mem_ball.mpr (he.trans_lt (hz.trans (by norm_num)))
  have hb := hlo _ hy
  rw [add_sub_cancel_left] at hb
  refine abs_le.mpr ⟨?_, hhi _ (norm_pos_iff.mpr h) hz.le _ (mem_closedBall.mpr he.le)⟩
  rw [← neg_mul]
  apply le_trans _ hb
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact neg_le_neg (le_trans (by linarith only [hM] : M / 2 ≤ M) (le_mul_of_one_le_left hM.le hC))

/-- Uniform Lᵖ control of the slope and quadratic remainder at almost every
point, given local estimates at contacts with controlled source average. -/
theorem exists_controlled_quadratic_contacts (n : ℕ) (hq : 0 < q) (hpq : q < p)
    (hδ : 0 < δ) (hA : 1 < A) (hC : 1 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ ε : ℝ, 0 ≤ ε → 16 ^ n * ε * A ^ p ≤ 1 / 2 →
      ∀ M : ℝ, 0 < M → ∀ f : Point n → ℝ, Continuous f →
      HasCompactSupport f → (∀ x, 0 ≤ f x) →
      ∀ G : ℕ → Set (Point n), (∀ k, IsCompact (G k)) →
      (∀ k, G k ⊆ closedBall 0 1) → (∀ k, G k ⊆ G (k + 1)) → (G 0).Nonempty →
      (∀ k, ∀ y ∈ G k, ∀ r : ℝ, 0 < r → r ≤ 4 →
        (∃ z ∈ ball y r, z ∉ high_average (fun x => f x ^ q) ((δ * (A ^ k * M)) ^ q)) →
        volume.real ((ball 0 1 \ G (k + 1)) ∩ closedBall y r) ≤
          ε * volume.real (ball y r)) →
      ∀ v : Point n → ℝ,
      (∀ k, ∀ x ∈ G k, x ∈ ball 0 1 →
        x ∉ high_average (fun y => f y ^ q) ((δ * (A ^ k * M)) ^ q) →
        ∃ a : Point n, ‖a‖ ≤ C * (A ^ k * M) ∧
          (∀ y ∈ ball x 2, -((A ^ k * M) / 2) * ‖y - x‖ ^ 2 ≤ v y - v x - ⟪a, y - x⟫) ∧
          (∀ r : ℝ, 0 < r → r ≤ 1 → ∀ y ∈ closedBall x r,
            v y - v x - ⟪a, y - x⟫ ≤ C * (A ^ k * M) * r ^ 2)) →
      ∃ (F : Point n → ℝ) (d : Point n → Point n), Measurable F ∧ (∀ x, 0 ≤ F x) ∧
        eLpNorm F (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤
          ENNReal.ofReal D * (ENNReal.ofReal M + eLpNorm f (ENNReal.ofReal p) volume) ∧
        ∀ᵐ x ∂volume.restrict (ball 0 1), ‖d x‖ ≤ F x ∧
          ∀ z, ‖z‖ < 1 → |v (x + z) - v x - ⟪d x, z⟫| ≤ F x * ‖z‖ ^ 2 := by
  have hC0 := zero_lt_one.trans_le hC
  obtain ⟨D, hD, hscale⟩ := exists_contact_scale n hq hpq hδ hA
  refine ⟨C * D, mul_pos hC0 hD, ?_⟩
  intro ε hε hsmall M hM f hc hs hf G hG hsub hmono hne hloc v hcontact
  obtain ⟨F, hFm, hF0, hFp, hFg⟩ :=
    hscale ε hε hsmall M hM f hc hs hf G hG hsub hmono hne hloc
  have hsel : ∀ x ∈ ball (0 : Point n) 1, (∃ k : ℕ, x ∈ G k ∧
      x ∉ high_average (fun y => f y ^ q) ((δ * (A ^ k * M)) ^ q) ∧ A ^ k * M ≤ F x) →
      ∃ a : Point n, ‖a‖ ≤ C * F x ∧ ∀ z, ‖z‖ < 1 →
        |v (x + z) - v x - ⟪a, z⟫| ≤ C * F x * ‖z‖ ^ 2 := by
    rintro x hx ⟨k, hg, hout, hle⟩
    obtain ⟨a, ha, hlo, hhi⟩ := hcontact k x hg hx hout
    have hb := mul_le_mul_of_nonneg_left hle hC0.le
    refine ⟨a, ha.trans hb, ?_⟩
    intro z hz
    have hu := quadratic_bound_of_ball_estimates (u := fun y => v y - v x - ⟪a, y - x⟫)
      (x := x) hC (mul_pos (pow_pos (zero_lt_one.trans hA) k) hM) (by simp) hlo hhi z hz
    rw [add_sub_cancel_left] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
  choose! d hd hquad using hsel
  refine ⟨C • F, d, measurable_const.mul hFm, fun x => mul_nonneg hC0.le (hF0 x), ?_, ?_⟩
  · rw [eLpNorm_const_smul, Real.enorm_of_nonneg hC0.le,
      ENNReal.ofReal_mul hC0.le, mul_assoc]
    exact mul_le_mul_right hFp _
  · filter_upwards [hFg, ae_restrict_mem (μ := volume) measurableSet_ball] with x hx hxb
    exact ⟨hd x hxb hx.2, hquad x hxb hx.2⟩

end EndpointFN.Foundation

end
