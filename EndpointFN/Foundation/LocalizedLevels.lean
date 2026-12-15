module

public import EndpointFN.Foundation.MaximalCover
import EndpointFN.Foundation.SubcriticalLevels
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Localization of the subcritical level estimates -/

public section

open MeasureTheory Metric Set

namespace EndpointFN.Foundation

variable {n : ℕ} {q D B t r : ℝ} {f : Point n → ℝ} {x z : Point n}

theorem exists_localized_levels (hq : 1 < q) (hD : 0 < D) (hB : 0 < B)
    (hDB : D^n ≤ B^q) (hr : 0 < r) (ht : 0 < t)
    (hc : Continuous f) (hf : ∀ y, 0 ≤ f y)
    (hz : z ∈ ball x (2*r))
    (hgood : z ∉ high_average (fun y => f y ^ q) (t^q)) :
    ∃ g : Point n → ℝ, Continuous g ∧ (∀ y, 0 ≤ g y) ∧
      tsupport g ⊆ closedBall x (2*r) ∧ EqOn g f (ball x r) ∧
      ∀ k : ℕ, volume.real {y | (2^n*t) * B ^ k ≤ g y} ≤
        (r / D ^ k) ^ n * volume.real (ball (0 : Point n) 1) := by
  have hq' := zero_lt_one.trans hq
  let θ : ContDiffBump x := ⟨r,2*r,hr,by linarith⟩
  let g := fun y => θ y * f y
  let G := (ball x (2*r)).indicator (fun y => f y ^ q)
  have hgc : Continuous g := θ.continuous.mul hc
  have hgs : tsupport g ⊆ closedBall x (2*r) := by
    refine closure_minimal ?_ isClosed_closedBall
    intro y hy
    by_contra hm
    have hdist : θ.rOut ≤ dist y x := (lt_of_not_ge (mt mem_closedBall.mpr hm)).le
    exact hy (by unfold g; rw [θ.zero_of_le_dist hdist,zero_mul])
  have hgk : HasCompactSupport g :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hgs
  refine ⟨g,hgc,fun y => mul_nonneg θ.nonneg (hf y),hgs,?_,?_⟩
  · intro y hy
    unfold g
    rw [θ.one_of_mem_closedBall (ball_subset_closedBall hy),one_mul]
  have hgi : Integrable G := by
    have hi := (hc.rpow_const (p := q) (fun _ => Or.inr hq'.le)).continuousOn.integrableOn_compact
      (isCompact_closedBall x (2*r)) (μ := volume)
    exact (hi.mono_set ball_subset_closedBall).integrable_indicator measurableSet_ball
  have hgp : ∀ y, 0 ≤ G y :=
    indicator_nonneg fun y _ => Real.rpow_nonneg (hf y) q
  have hle (y) : g y ^ q ≤ G y := by
    unfold g G
    by_cases hy : y ∈ ball x (2*r)
    · rw [indicator_of_mem hy]
      exact Real.rpow_le_rpow (mul_nonneg θ.nonneg (hf y))
        ((mul_le_mul_of_nonneg_right θ.le_one (hf y)).trans_eq (one_mul _)) hq'.le
    · rw [indicator_of_notMem hy,θ.zero_of_le_dist (not_lt.mp (mt mem_ball.mpr hy)),
        zero_mul,Real.zero_rpow hq'.ne']
  refine source_levels_of_subcritical_bound hq' hD hB hDB (by positivity) hgc hgk hgi hgp hle ?_
  have hlow : (∫ y in ball x (2*r), f y^q) ≤ t^q * volume.real (ball x (2*r)) :=
    le_of_not_gt fun h => hgood (ball_subset_high_average (by positivity) h hz)
  unfold G
  rw [integral_indicator measurableSet_ball]
  refine hlow.trans ?_
  rw [real_volume_ball x (show 0 < 2*r by positivity),mul_pow,
    Real.mul_rpow (by positivity) ht.le, mul_assoc ((2:ℝ)^n), ← mul_assoc, mul_comm (t^q)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Real.self_le_rpow_of_one_le (one_le_pow₀ (by norm_num)) hq.le) (by positivity))
      (by positivity)

end EndpointFN.Foundation
end
