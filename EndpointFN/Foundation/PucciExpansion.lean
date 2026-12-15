module

public import EndpointFN.Foundation.PucciSecondPoint
public import EndpointFN.Frozen.AffineError
import EndpointFN.Foundation.DyadicQuotient
import EndpointFN.Analysis.Dyadic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Quadratic affine approximation for the maximal Pucci equation

Apply the dyadic linear approximation to the interior second differences at
exponent one. The slope of that approximation is the actual gradient.
-/

public section

open Metric Set Filter
open scoped Topology RealInnerProductSpace

namespace EndpointFN.Foundation

variable {n : ℕ} {l L : ℝ}

theorem exists_pucci_quadratic_expansion (hn : 2 ≤ n) (hl : 0 < l) (hlL : l < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Point n) (r : ℝ) (h : Point n → ℝ) (M : ℝ),
      0 < r → 0 ≤ M → homogeneous_solution (pucci L l) (ball x r) h →
      (∀ z ∈ ball x r, |h z| ≤ M) → DifferentiableAt ℝ h x ∧
      ∀ z ∈ ball x (r/16), affineError h x (gradient h x) z ≤ C * M * dist z x ^ 2 / r ^ 2 := by
  obtain ⟨D, hD, hbound⟩ := exists_pucci_second_diff_bound hn hl hlL
  refine ⟨8*D, by positivity, ?_⟩
  intro x r h M hr hM hu hb
  let K := 4*D*M / r^2
  have hK : 0 ≤ K := by unfold K; positivity
  have hxc := hu.2.1.continuousAt (ball_mem_nhds x hr)
  have hr₀ : 0 < r/16 := by positivity
  have hdiff (z) (hz : z ∈ ball x (r/16)) (v : Point n) (hv : ‖v‖ < r/16) :
      |h (z+v) + h (z-v) - 2*h z| ≤ K * ‖v‖ ^ (1 + (1 : ℝ)) := by
    have hsub : ball z (r/2) ⊆ ball x r :=
      ball_subset_ball' (by linarith only [mem_ball.mp hz, hr])
    have hs : homogeneous_solution (pucci L l) (ball z (r/2)) h := by
      refine ⟨isOpen_ball, hu.2.1.mono hsub, ?_⟩
      intro y hy w hw H hH
      obtain ⟨h₁, h₂⟩ := hu.2.2 y (hsub hy) w hw H hH
      exact ⟨fun hm => h₁ ((hm.isLocalMax (isOpen_ball.mem_nhds hy)).isLocalMaxOn _),
        fun hm => h₂ ((hm.isLocalMin (isOpen_ball.mem_nhds hy)).isLocalMinOn _)⟩
    have hv' : v ∈ ball (0 : Point n) (r/2/8) :=
      mem_ball_zero_iff.mpr (by linarith only [hv])
    refine (hbound z (r/2) h M (half_pos hr) hM hs (fun y hy => hb _ (hsub hy)) v hv').trans_eq ?_
    rw [one_add_one_eq_two, Real.rpow_two]
    unfold K
    field_simp
    ring
  obtain ⟨A, hA⟩ := exists_linear_approximation_of_second_difference zero_lt_one hK hr₀ hxc hdiff
  let b := (InnerProductSpace.toDual ℝ (Point n)).symm A
  have he (z) (hz : z ∈ ball x (r/16)) : affineError h x b z ≤ 2*K*dist z x ^ 2 := by
    rw [affineError, InnerProductSpace.toDual_symm_apply, dist_eq_norm]
    have h := hA (z-x) (by rwa [← dist_eq_norm, ← mem_ball])
    rw [add_sub_cancel, Real.rpow_one, one_add_one_eq_two, Real.rpow_two] at h
    norm_num only at h
    exact h
  have hg : HasGradientAt h b x := by
    apply Analysis.gradient_of_pointwise_error (g := fun s => 2*K*s) hr₀
    · have ht : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [mul_zero] using ht.const_mul (2*K)
    · intro z hz _
      exact (he z hz).trans_eq (by ring)
  refine ⟨hg.differentiableAt, fun z hz => ?_⟩
  rw [hg.gradient]
  refine (he z hz).trans_eq ?_
  unfold K
  ring

end EndpointFN.Foundation

end
