module

public import EndpointFN.Foundation.IncrementEstimate
import EndpointFN.Foundation.DoublingDifference
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Interior iteration of translated differences

The first-difference bound is uniform in the equation and in the function.
The step threshold may decrease at each improvement of the exponent. The last
step crosses exponent one using a full Hölder increment instead of a half step.
-/

@[expose] public section

open Set Metric

namespace EndpointFN.Foundation

/-- Interior first-difference control on every smaller concentric ball. -/
def firstDifferenceBound (n : ℕ) (l L β : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t < 1 → ∃ δ D : ℝ, 0 < δ ∧ 0 ≤ D ∧
    ∀ F : Sym n → ℝ, in_family l L F → ∀ u : Point n → ℝ,
      homogeneous_solution F (ball 0 1) u →
      ∀ M : ℝ, 0 ≤ M → (∀ z ∈ ball 0 1, |u z| ≤ M) →
      ∀ x ∈ ball 0 t, ∀ v : Point n, 0 < ‖v‖ → ‖v‖ < δ →
        |u (x+v) - u x| ≤ D * M * ‖v‖^β

/-- One common pair of constants for both signs on each ball. -/
def pucciHolderEstimate (n : ℕ) (l L γ K : ℝ) : Prop :=
  ∀ (a : Point n) (R : ℝ), 0 < R → ∀ f : Point n → ℝ,
    ContinuousOn f (ball a R) →
    ordinary_subsolution (pucci L l) (ball a R) (-f) →
    ordinary_subsolution (pucci L l) (ball a R) (- -f) →
    ∀ M : ℝ, 0 ≤ M → (∀ z ∈ ball a R, |f z| ≤ M) →
    ∀ y ∈ ball a (R/2), ∀ z ∈ ball a (R/2),
      |f y - f z| ≤ K * M * (dist y z / R)^γ

variable {n : ℕ} {l L γ β σ K : ℝ}

private theorem increment_size {u : Point n → ℝ} {x v : Point n} {t M : ℝ}
    (hM : ∀ z ∈ ball 0 1, |u z| ≤ M) (hx : x ∈ ball 0 t) (hv : ‖v‖ < 1-t) :
    |u (x+v) - u x| ≤ 2*M := by
  have hx' : ‖x‖ < t := by simpa using hx
  have hy : x+v ∈ ball (0 : Point n) 1 := by
    rw [mem_ball, dist_zero_right]
    exact lt_of_le_of_lt (norm_add_le x v) (by linarith)
  have hz : x ∈ ball (0 : Point n) 1 := by
    rw [mem_ball, dist_zero_right]
    linarith only [hx', hv, norm_nonneg v]
  exact (abs_sub _ _).trans ((add_le_add (hM _ hy) (hM _ hz)).trans_eq (two_mul M).symm)

theorem firstDifferenceBound_zero (n : ℕ) (l L : ℝ) : firstDifferenceBound n l L 0 := by
  intro t _ ht
  refine ⟨1-t, 2, sub_pos.mpr ht, by norm_num, ?_⟩
  intro _ _ _ _ M _ hM x hx v _ hv
  rw [Real.rpow_zero, mul_one]
  exact increment_size hM hx hv

/-- Use the estimate on an intermediate ball. The gap from its boundary is
chosen before the equation, the function and the translation. -/
theorem improved_second_difference (hn : 0 < n) (hl : 0 < l) (hlL : l ≤ L)
    (hK : 0 < K) (hks : pucciHolderEstimate n l L γ K)
    (hσ : σ ≤ γ) (hf : firstDifferenceBound n l L β)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 2*ρ ≤ 1-t ∧ 0 ≤ C ∧
      ∀ F : Sym n → ℝ, in_family l L F → ∀ u : Point n → ℝ,
        homogeneous_solution F (ball 0 1) u →
        ∀ M : ℝ, 0 ≤ M → (∀ z ∈ ball 0 1, |u z| ≤ M) →
        ∀ x ∈ ball 0 t, ∀ v : Point n, 0 < ‖v‖ → ‖v‖ < ρ →
        ∀ z, dist z x = ‖v‖ →
          |(u (z+v) - u z) - (u (x+v) - u x)| ≤ C * M * ‖v‖^(β+σ) := by
  let R := (1-t)/4
  have hR : 0 < R := by unfold R; linarith
  obtain ⟨δ, D, hd, hD, hh⟩ := hf (t+R) (add_pos ht hR) (by unfold R; linarith)
  refine ⟨min δ (R/2), K*D / R^γ, lt_min hd (half_pos hR),
    by linarith only [min_le_right δ (R/2), show 4*R = 1-t by unfold R; ring, hR],
    by positivity, ?_⟩
  intro F hF u hu M hm hM x hx v hv hv' z hz
  obtain ⟨hvδ, hvR⟩ := lt_min_iff.mp hv'
  have hxu : ‖x‖ < t := by simpa using hx
  have hz' : z ∈ ball x (R/2) := mem_ball.mpr (hz.trans_lt hvR)
  have hsize : ‖x‖ + 2*R ≤ 1 := by unfold R; linarith
  have h := second_difference_step hn hl hlL hks hF hu hR hsize hvR
    (show 0 ≤ D * M * ‖v‖^β by positivity) (fun y hy => by
      apply hh F hF u hu M hm hM y _ v hv hvδ
      rw [mem_ball, dist_zero_right]
      rw [mem_ball, dist_eq_norm] at hy
      linarith only [norm_le_norm_sub_add y x, hy, hxu]) z hz'
  rw [hz, Real.div_rpow hv.le hR.le] at h
  apply h.trans
  rw [Real.rpow_add hv]
  have hv1 : ‖v‖ ≤ 1 := by unfold R at hvR; linarith
  calc
    _ = (K*D/R^γ) * M * (‖v‖^β * ‖v‖^γ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hv hv1 hσ) (by positivity)) (by positivity)

theorem firstDifferenceBound_step (hn : 0 < n) (hl : 0 < l) (hlL : l ≤ L)
    (hK : 0 < K) (hks : pucciHolderEstimate n l L γ K)
    (hσ : σ ≤ γ) (hf : firstDifferenceBound n l L β)
    (hp : 0 < β+σ) (hp' : β+σ < 1) : firstDifferenceBound n l L (β+σ) := by
  intro t ht ht'
  obtain ⟨ρ, C, hr, hr', _, hh⟩ := improved_second_difference hn hl hlL hK hks hσ hf ht ht'
  obtain ⟨D, hD, h⟩ := first_difference_of_second_difference (K := C) hp hp' hr
  refine ⟨ρ, D, hr, hD, ?_⟩
  intro F hF u hu M hm hM x hx
  exact h n u x M hm (fun _ hv => increment_size hM hx (hv.trans_le hr'))
    (fun v hv hv' => hh F hF u hu M hm hM x hx v hv hv' (x+v) (by simp))

theorem firstDifferenceBound_multiple (hn : 0 < n) (hl : 0 < l) (hlL : l ≤ L)
    (hK : 0 < K) (hks : pucciHolderEstimate n l L γ K)
    (hs : 0 < σ) (hσ : σ ≤ γ) (m : ℕ) (h : (m : ℝ)*σ < 1) :
    firstDifferenceBound n l L ((m : ℝ)*σ) := by
  induction m with
  | zero => simpa only [Nat.cast_zero, zero_mul] using firstDifferenceBound_zero n l L
  | succ m ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at h ⊢
    exact firstDifferenceBound_step hn hl hlL hK hks hσ (ih (by linarith)) (by positivity) h

theorem exists_sublinear_multiple (hg : 0 < γ) :
    ∃ m : ℕ, (m : ℝ)*(γ/2) < 1 ∧ 1 < (m : ℝ)*(γ/2) + γ := by
  have hs := half_pos hg
  let k := ⌈1 / (γ/2)⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have he : (↑(k-1) : ℝ) = (k:ℝ)-1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  have hlo : 1 ≤ (k:ℝ)*(γ/2) := (div_le_iff₀ hs).mp (Nat.le_ceil _)
  have hhi : (k:ℝ)*(γ/2) < 1 + γ/2 := by
    have h : (k : ℝ) < 1/(γ/2) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hh := mul_lt_mul_of_pos_right h hs
    rwa [add_mul, div_mul_cancel₀ _ hs.ne', one_mul] at hh
  refine ⟨k-1, ?_, ?_⟩ <;> rw [he] <;> linarith

end EndpointFN.Foundation
end
