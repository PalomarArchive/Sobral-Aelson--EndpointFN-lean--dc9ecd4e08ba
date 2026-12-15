module

public import EndpointFN.Profile.ProfileCompact
import EndpointFN.Profile.ProfileWeak
import EndpointFN.Profile.ProfileStrong
import EndpointFN.Profile.ConeFailure

/-! # Local strong and weak thresholds for Proposition 7.1

The upper estimates yield weak membership at m = 1 and strong membership
for the iterated logarithm at every real m. The cone lower estimate on
the first source gives both nonmembership assertions.
-/

public section

open MeasureTheory Set Metric

namespace EndpointFN.Profile

/-- Distributional consequences for the two actual continuous punctured sources. -/
theorem profile_tails {n : ℕ} {α m : ℝ} {g k : Point n → ℝ}
    (hn : 2 ≤ n) (ha : 0 < α) (ha1 : α < 1)
    (hg : ContinuousOn g (ball 0 1 \ {0})) (hk : ContinuousOn k (ball 0 1 \ {0}))
    (hupper : ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ x ∈ ball 0 1 \ {0}, ‖x‖ < δ →
        let b := 1 + Real.log (1 / ‖x‖)
        |g x| ≤ C * ‖x‖ ^ (α - 1) * b ^ (m - 1) ∧
        |k x| ≤ C * ‖x‖ ^ (α - 1) * Real.log b ^ (m - 1) / b)
    (hcone : 1 ≤ m → ∃ e : Point n, ‖e‖ = 1 ∧
      ∃ c δ ε : ℝ, 0 < c ∧ 0 < δ ∧ 0 < ε ∧
      ∀ x ∈ ball 0 1 \ {0}, ‖x‖ < δ → dist (‖x‖⁻¹ • x) e < ε →
        c * ‖x‖ ^ (α - 1) * (1 + Real.log (1 / ‖x‖)) ^ (m - 1) ≤ |g x|) :
    let p := (n : ℝ) / (1 - α)
    (m = 1 → local_weak_lp p (ball 0 1) g ∧ ¬ local_lp p (ball 0 1) g) ∧
    (1 < m → ¬ local_weak_lp p (ball 0 1) g) ∧ local_lp p (ball 0 1) k := by
  intro p
  obtain ⟨hp, _, he, _⟩ := profile_critical_exponent hn ha ha1
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hsub : closedBall (0 : Point n) (1 / 2) ⊆ ball 0 1 :=
    closedBall_subset_ball (by norm_num)
  obtain ⟨C, δ, hC, hδ, hu⟩ := hupper
  refine ⟨?_, ?_, profile_strong_source hn hp he hk hδ (C := C) (m := m)
    (fun x hx hxr => (hu x hx hxr).2)⟩
  · rintro rfl
    obtain ⟨e, he₀, c, δ', ε, hc, hδ', hε, hl⟩ := hcone le_rfl
    constructor
    · apply profile_weak_threshold hn ha1 hp₀ he hg hC hδ
      intro x hx hxr
      simpa only [sub_self, Real.rpow_zero, mul_one] using (hu x hx hxr).1
    · intro hstrong
      apply profile_cone_not_memLp (g := g) hn ha1 hp₀ he he₀ hc hδ' hε _
        (hstrong.2.2 _ (isCompact_closedBall _ _) hsub)
      simpa only [sub_self, Real.rpow_zero, mul_one] using hl
  · intro hm hweak
    obtain ⟨e, he₀, c, δ', ε, hc, hδ', hε, hl⟩ := hcone hm.le
    obtain ⟨M, hM, hbound⟩ := (hweak.2.2 _ (isCompact_closedBall _ _) hsub).2
    obtain ⟨t, ht, hlt⟩ := profile_cone_unbounded ha1 hm hp₀ he he₀ hc hδ' hε hl M hM
    exact hlt.not_ge (hbound t ht)

end EndpointFN.Profile

end
