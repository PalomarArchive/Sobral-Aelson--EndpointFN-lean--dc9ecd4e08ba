module

public import EndpointFN.Frozen.Point
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Hölder estimates by oscillation decay

A range gain on one fixed pair of balls yields a Hölder exponent and constant
chosen before the solution, size bound, center and radius. The scaled upper and
lower inequalities are used separately, so P may describe a one-sided PDE class.

The interval iteration follows the argument credited in NOTICE.md.
Here the decay is converted into a power law at every distance.
-/

public section

open Set Metric Filter
open scoped Topology

namespace EndpointFN.Foundation

variable {n : ℕ}

/-- Continuity in the exponent gives a strictly subunit positive power
whose value at the radius ratio dominates the oscillation ratio. -/
private theorem exists_oscillation_exponent {c β : ℝ} (hc : 0 < c) (hβ : β < 1) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ β ≤ c ^ γ := by
  have hg : ∀ᶠ γ : ℝ in 𝓝 0, β < c ^ γ :=
    (Real.continuous_const_rpow hc.ne').continuousAt.eventually
      (lt_mem_nhds (by simpa only [Real.rpow_zero] using hβ))
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp hg
  obtain ⟨γ, hγ, hγ'⟩ := exists_between (lt_min hδ zero_lt_one)
  refine ⟨γ, hγ, hγ'.trans_le (min_le_right _ _), (h ?_).le⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hγ]
  exact hγ'.trans_le (min_le_left _ _)

/-- Compare a distance with adjacent powers of the radius ratio. Beyond
the initial scale, use only the global oscillation bound. -/
private theorem holder_bound_of_geometric_decay {c β γ R M d t : ℝ}
    (hc : 0 < c) (hc₁ : c < 1) (hβ : 0 ≤ β) (hγ : 0 < γ) (hpow : β ≤ c ^ γ)
    (hR : 0 < R) (hM : 0 ≤ M) (hd : 0 < d) (hglobal : t ≤ 2 * M)
    (hdecay : ∀ k : ℕ, d ≤ R / 2 * c ^ k → t ≤ 2 * M * β ^ k) :
    t ≤ 2 * (2 / c) ^ γ * M * (d / R) ^ γ := by
  obtain ⟨k, hk, hbound⟩ : ∃ k : ℕ, c ^ (k + 1) < 2 * (d / R) ∧ t ≤ 2 * M * β ^ k := by
    rcases le_or_gt (2 * (d / R)) 1 with h | h
    · obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near_of_lt_one (by positivity) h hc hc₁
      refine ⟨k, hk, hdecay k ?_⟩
      rw [← mul_div_assoc, div_le_iff₀ hR] at hk'
      linarith only [hk']
    · exact ⟨0, by simpa only [zero_add, pow_one] using hc₁.trans h,
        by simpa only [pow_zero, mul_one] using hglobal⟩
  have hrad : c ^ k ≤ (2 / c) * (d / R) := by
    rw [pow_succ] at hk
    calc
      c ^ k ≤ 2 * (d / R) / c := (le_div_iff₀ hc).mpr hk.le
      _ = _ := by ring
  calc
    t ≤ 2 * M * β ^ k := hbound
    _ ≤ 2 * M * (c ^ γ) ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hβ hpow k) (by positivity)
    _ = 2 * M * (c ^ k) ^ γ := by rw [Real.rpow_pow_comm hc.le]
    _ ≤ 2 * M * ((2 / c) * (d / R)) ^ γ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (pow_nonneg hc.le k) hrad hγ.le)
        (by positivity)
    _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity)]; ring

/-- Normalize a positive-width interval on a closed ball, apply the dichotomy
on the reference domain, then undo both rescalings. -/
private theorem refine_oscillation_interval {P : (Point n → ℝ) → Set (Point n) → Prop}
    {D θ : ℝ} (hD : 1 < D)
    (hscale : ∀ (u : Point n → ℝ) (U V : Set (Point n)) (z : Point n) (s A b : ℝ),
      P u U → IsOpen V → 0 < s → 0 < A → MapsTo (fun y => z + s • y) V U →
        P (fun y => A * u (z + s • y) + b) V)
    (hgain : ∀ f : Point n → ℝ, ContinuousOn f (ball 0 D) →
      P f (ball 0 D) → P (fun y => 1 - f y) (ball 0 D) →
      (∀ y ∈ ball 0 D, 0 ≤ f y ∧ f y ≤ 1) →
      (∀ y ∈ closedBall 0 (1 / 2), θ ≤ f y) ∨ (∀ y ∈ closedBall 0 (1 / 2), f y ≤ 1 - θ))
    {U : Set (Point n)} {u : Point n → ℝ} {x : Point n} {r l w : ℝ}
    (hu : ContinuousOn u U) (hp : P u U) (hn : P (-u) U)
    (hr : 0 < r) (hw : 0 < w) (hsub : closedBall x r ⊆ U)
    (hval : ∀ y ∈ closedBall x r, l ≤ u y ∧ u y ≤ l + w) :
    ∃ l' : ℝ, ∀ y ∈ closedBall x (r * (1 / (2 * D))),
      l' ≤ u y ∧ u y ≤ l' + (1 - θ) * w := by
  have hD₀ : 0 < D := zero_lt_one.trans hD
  let s := r / D
  have hs : 0 < s := div_pos hr hD₀
  let T := fun y : Point n => x + s • y
  have hT : MapsTo T (ball 0 D) (closedBall x r) := by
    intro y hy
    have hy' : ‖y‖ < D := by simpa only [mem_ball, dist_zero_right] using hy
    simp only [T, mem_closedBall, dist_eq_norm, add_sub_cancel_left,
      norm_smul, Real.norm_of_nonneg hs.le]
    exact (mul_le_mul_of_nonneg_left hy'.le hs.le).trans_eq (div_mul_cancel₀ _ hD₀.ne')
  have htU := hT.mono_right hsub
  let f := fun y => (u (T y) - l) / w
  have htc : Continuous T := continuous_const.add (continuous_const_smul s)
  have hf : ContinuousOn f (ball 0 D) :=
    ((hu.comp htc.continuousOn htU).sub continuousOn_const).div_const w
  have hpf : P f (ball 0 D) := by
    have he : f = fun y => w⁻¹ * u (x + s • y) + -(l / w) := by
      funext y
      dsimp only [f, T]
      ring
    rw [he]
    exact hscale _ _ _ _ _ _ _ hp isOpen_ball hs (inv_pos.mpr hw) htU
  have hnf : P (fun y => 1 - f y) (ball 0 D) := by
    have he : (fun y => 1 - f y) = fun y => w⁻¹ * (-u) (x + s • y) + (1 + l / w) := by
      funext y
      dsimp only [f, T, Pi.neg_apply]
      ring
    rw [he]
    exact hscale _ _ _ _ _ _ _ hn isOpen_ball hs (inv_pos.mpr hw) htU
  have hunit (y) (hy : y ∈ ball 0 D) : 0 ≤ f y ∧ f y ≤ 1 := by
    obtain ⟨hlo, hhi⟩ := hval _ (hT hy)
    exact ⟨div_nonneg (sub_nonneg.mpr hlo) hw.le, (div_le_iff₀ hw).mpr (by linarith only [hhi])⟩
  have hinv (y : Point n) : T (s⁻¹ • (y - x)) = y := by
    dsimp only [T]
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    abel
  have hsmall (y) (hy : y ∈ closedBall x (r * (1 / (2 * D)))) :
      s⁻¹ • (y - x) ∈ closedBall (0 : Point n) (1 / 2) := by
    have hdist : ‖y - x‖ ≤ s / 2 := by
      rw [← dist_eq_norm, show s / 2 = r * (1 / (2 * D)) by dsimp only [s]; ring]
      exact hy
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hs).le]
    exact (mul_le_mul_of_nonneg_left hdist (inv_pos.mpr hs).le).trans_eq (by field_simp)
  have hnest : closedBall x (r * (1 / (2 * D))) ⊆ closedBall x r := by
    apply closedBall_subset_closedBall
    apply mul_le_of_le_one_right hr.le
    exact (div_le_iff₀ (by positivity)).mpr (by linarith only [hD])
  rcases hgain f hf hpf hnf hunit with hlo | hhi
  · refine ⟨l + θ * w, ?_⟩
    intro y hy
    have h := (le_div_iff₀ hw).mp (hlo _ (hsmall y hy))
    rw [hinv] at h
    exact ⟨by linarith only [h], by linarith only [(hval y (hnest hy)).2]⟩
  · refine ⟨l, ?_⟩
    intro y hy
    have h := (div_le_iff₀ hw).mp (hhi _ (hsmall y hy))
    rw [hinv] at h
    exact ⟨(hval y (hnest hy)).1, by linarith only [h]⟩

/-- A fixed range gain gives a uniform interior Hölder estimate on every ball.
The predicate P is preserved by positive rescaling, translation and restriction
to an open subdomain. Both signs are required on the original ball. -/
theorem exists_holder_of_range_gain (P : (Point n → ℝ) → Set (Point n) → Prop)
    (hscale : ∀ (u : Point n → ℝ) (U V : Set (Point n)) (z : Point n) (s A b : ℝ),
      P u U → IsOpen V → 0 < s → 0 < A → MapsTo (fun y => z + s • y) V U →
        P (fun y => A * u (z + s • y) + b) V)
    (hgain : ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ u : Point n → ℝ,
      ContinuousOn u (ball 0 (32 * ((n : ℝ) + 1))) →
      P u (ball 0 (32 * ((n : ℝ) + 1))) →
      P (fun y => 1 - u y) (ball 0 (32 * ((n : ℝ) + 1))) →
      (∀ y ∈ ball 0 (32 * ((n : ℝ) + 1)), 0 ≤ u y ∧ u y ≤ 1) →
      (∀ y ∈ closedBall 0 (1 / 2), θ ≤ u y) ∨ (∀ y ∈ closedBall 0 (1 / 2), u y ≤ 1 - θ)) :
    ∃ γ K : ℝ, 0 < γ ∧ γ < 1 ∧ 0 < K ∧
      ∀ (a : Point n) (R : ℝ), 0 < R → ∀ u : Point n → ℝ, ContinuousOn u (ball a R) →
        P u (ball a R) → P (-u) (ball a R) →
        ∀ M : ℝ, 0 ≤ M → (∀ z ∈ ball a R, |u z| ≤ M) →
        ∀ x ∈ ball a (R / 2), ∀ y ∈ ball a (R / 2),
          |u x - u y| ≤ K * M * (dist x y / R) ^ γ := by
  obtain ⟨θ, hθ, hθ₁, hg⟩ := hgain
  let D := 32 * ((n : ℝ) + 1)
  have hD : 1 < D := by
    dsimp only [D]
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  let c := 1 / (2 * D)
  have hc : 0 < c := by dsimp only [c, D]; positivity
  have hc₁ : c < 1 := by
    have hD₀ := zero_lt_one.trans hD
    exact (div_lt_iff₀ (by positivity : 0 < 2 * D)).mpr (by linarith only [hD])
  let β := 1 - θ
  have hβ : 0 < β := sub_pos.mpr hθ₁
  have hβ₁ : β < 1 := sub_lt_self _ hθ
  obtain ⟨γ, hγ, hγ₁, hpow⟩ := exists_oscillation_exponent hc hβ₁
  refine ⟨γ, 2 * (2 / c) ^ γ, hγ, hγ₁, by positivity, ?_⟩
  intro a R hR u hu hp hn M hM hbound x hx y hy
  have hhalf : ball a (R / 2) ⊆ ball a R := ball_subset_ball (half_lt_self hR).le
  have hglobal : |u x - u y| ≤ 2 * M := by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (hbound x (hhalf hx)) (hbound y (hhalf hy)))
  rcases hM.eq_or_lt with hM0 | hMpos
  · subst M
    simpa only [mul_zero, zero_mul] using hglobal
  by_cases hxy : x = y
  · rw [hxy, sub_self, abs_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
  apply holder_bound_of_geometric_decay hc hc₁ hβ.le hγ hpow hR hM (dist_pos.mpr hxy) hglobal
  have hinside (k : ℕ) : closedBall x (R / 2 * c ^ k) ⊆ ball a R := by
    intro z hz
    have hz' : dist z x ≤ R / 2 :=
      (mem_closedBall.mp hz).trans (mul_le_of_le_one_right (half_pos hR).le
        (pow_le_one₀ hc.le hc₁.le))
    exact (dist_triangle z x a).trans_lt
      ((add_lt_add_of_le_of_lt hz' (mem_ball.mp hx)).trans_eq (add_halves R))
  have hinterval (k : ℕ) :
      ∃ l : ℝ, ∀ z ∈ closedBall x (R / 2 * c ^ k),
        l ≤ u z ∧ u z ≤ l + 2 * M * β ^ k := by
    induction k with
    | zero =>
      refine ⟨-M, ?_⟩
      intro z hz
      obtain ⟨hlo, hhi⟩ := abs_le.mp (hbound z (hinside 0 hz))
      rw [pow_zero, mul_one]
      exact ⟨hlo, by linarith only [hhi]⟩
    | succ k ih =>
      obtain ⟨l, hl⟩ := ih
      have hstep := refine_oscillation_interval hD hscale hg hu hp hn
        (by positivity) (by positivity) (hinside k) hl
      rw [show R / 2 * c ^ (k + 1) = R / 2 * c ^ k * c by rw [pow_succ, mul_assoc],
        show 2 * M * β ^ (k + 1) = β * (2 * M * β ^ k) by rw [pow_succ]; ring]
      exact hstep
  intro k hk
  obtain ⟨l, hl⟩ := hinterval k
  obtain ⟨hx₁, hx₂⟩ := hl x (mem_closedBall_self (by positivity))
  obtain ⟨hy₁, hy₂⟩ := hl y (mem_closedBall.mpr ((dist_comm y x).trans_le hk))
  exact abs_le.mpr ⟨by linarith only [hx₁, hy₂], by linarith only [hx₂, hy₁]⟩

end EndpointFN.Foundation

end
