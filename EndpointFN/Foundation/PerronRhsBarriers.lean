module

public import EndpointFN.Foundation.PerronRhsClass
public import EndpointFN.Frozen.InFamily
import EndpointFN.Foundation.BoundaryBarriers
import EndpointFN.Foundation.ClassicalContact
import EndpointFN.Foundation.PerronTest
import EndpointFN.Foundation.PerronTranslation
import EndpointFN.Foundation.Quadratic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Boundary barriers on an arbitrary sphere

Squared distance to a boundary point controls the boundary oscillation away
from that point. Subtracting a larger multiple of squared distance to the
center, adjusted to vanish on the sphere, gives any desired negative curvature.
-/

public section

open Set Metric

namespace EndpointFN.Foundation

variable {n : ℕ} {l L R ε : ℝ} {F : Sym n → ℝ} {x z : Point n}
  {φ g : Point n → ℝ}

private theorem sphere_oscillation_le_quadratic (hp : ContinuousOn φ (sphere x R))
    (hz : z ∈ sphere x R) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ sphere x R, |φ y - φ z| ≤ ε + C * ‖y-z‖ ^ 2 := by
  obtain ⟨δ, hδ, hloc⟩ := Metric.continuousWithinAt_iff.mp (hp z hz) ε hε
  obtain ⟨M, hM, hbd⟩ := ((isCompact_sphere x R).image_of_continuousOn
    (hp.sub (continuousOn_const (c := φ z)))).isBounded.exists_pos_norm_le
  let C := M / δ ^ 2
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C, hC, fun y hy => ?_⟩
  rw [← dist_eq_norm]
  rcases lt_or_ge (dist y z) δ with hs | hs
  · have h := hloc hy hs
    rw [Real.dist_eq] at h
    exact h.le.trans (le_add_of_nonneg_right (mul_nonneg hC (sq_nonneg _)))
  · have h := hbd _ (mem_image_of_mem (fun y => φ y - φ z) hy)
    rw [Real.norm_eq_abs] at h
    have hMδ : M = C * δ ^ 2 := (div_mul_cancel₀ M (by positivity : δ ^ 2 ≠ 0)).symm
    exact h.trans (hMδ.le.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hδ.le hs 2) hC).trans (le_add_of_nonneg_left hε.le)))

private theorem exists_concave_sphere_barrier (hp : ContinuousOn φ (sphere x R))
    (hz : z ∈ sphere x R) (hε : 0 < ε) (d : ℝ) :
    ∃ Q : Point n → ℝ, ContDiff ℝ 2 Q ∧
      (∀ y, has_hessian Q y (-((2*d) • (1 : Sym n)))) ∧ Q z = ε ∧
      ∀ y ∈ sphere x R, |φ y - φ z| ≤ Q y := by
  obtain ⟨C, _, hC⟩ := sphere_oscillation_le_quadratic hp hz hε
  let q := fun (b : Point n) (c : ℝ) (y : Point n) => c * ‖y - b‖ ^ 2
  have hd (b : Point n) (c : ℝ) : ContDiff ℝ 2 (q b c) :=
    contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  have hH (b : Point n) (c : ℝ) (y : Point n) :
      has_hessian (q b c) y ((2*c) • (1 : Sym n)) := by
    simpa only [sub_add_cancel] using has_hessian_translate (has_hessian_quadratic c (y-b)) b
  let a := ε + (C+d) * R ^ 2
  let Q := fun y => q z C y - q x (C+d) y + a
  have he (y : Point n) (hy : y ∈ sphere x R) : Q y = ε + C * ‖y-z‖ ^ 2 := by
    have hR : ‖y-x‖ = R := by simpa only [mem_sphere, dist_eq_norm] using hy
    dsimp only [Q, q, a]
    rw [hR]
    ring
  refine ⟨Q, ((hd z C).sub (hd x (C+d))).add contDiff_const, ?_,
    by simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
      using he z hz, fun y hy => (hC y hy).trans_eq (he y hy).symm⟩
  intro y
  have h := has_hessian_add_const (has_hessian_sub (hH z C y) (hH x (C+d) y)) a
  rw [← sub_smul, show 2*C - 2*(C+d) = -(2*d) by ring, neg_smul] at h
  exact h

/-- One constant curvature dominates both signs of a continuous source on the ball. -/
private theorem exists_source_curvature (hn : 0 < n) (hl : 0 < l) (hF : in_family l L F)
    (hg : ContinuousOn g (closedBall x R)) :
    ∃ d : ℝ, ∀ y ∈ closedBall x R,
      F (-((2*d) • (1 : Sym n))) ≤ g y ∧ g y ≤ F ((2*d) • (1 : Sym n)) := by
  obtain ⟨M, hM, hbd⟩ := ((isCompact_closedBall x R).image_of_continuousOn hg).isBounded.exists_pos_norm_le
  let d := M / (l * n)
  have hd : 0 < d := by unfold d; positivity
  have hdM : l * (2*d * n) = 2*M := by
    rw [show l * (2*d * n) = 2 * (d * (l * n)) by ring]
    rw [show d * (l * n) = M from div_mul_cancel₀ M (by positivity : l * (n : ℝ) ≠ 0)]
  have hlow := elliptic_shift_lower hF.1 0 (show 0 ≤ 2*d by positivity)
  have hhigh := elliptic_shift_upper hF.1 0 (show 0 ≤ 2*d by positivity)
  rw [hdM, zero_add, hF.2] at hlow
  rw [hdM, zero_sub, hF.2] at hhigh
  refine ⟨d, fun y hy => ?_⟩
  have h := hbd _ (mem_image_of_mem g hy)
  rw [Real.norm_eq_abs, abs_le] at h
  constructor <;> linarith only [hlow, hhigh, h.1, h.2, hM]

/-- A barrier below the data and an upper bound on the entire Perron class,
with prescribed error at a chosen point of the boundary. -/
theorem sphere_perron_rhs_pair (hn : 0 < n) (hl : 0 < l) (hF : in_family l L F)
    (hR : 0 < R) (hg : ContinuousOn g (closedBall x R))
    (hp : ContinuousOn φ (frontier (ball x R))) (hz : z ∈ frontier (ball x R)) (hε : 0 < ε) :
    ∃ v ∈ perronClassRhs F (ball x R) φ g, ∃ B : Point n → ℝ,
      Continuous B ∧ v z = φ z - ε ∧ B z = φ z + ε ∧
      ∀ u ∈ perronClassRhs F (ball x R) φ g, ∀ y ∈ closure (ball x R), u y ≤ B y := by
  obtain ⟨d, hd⟩ := exists_source_curvature hn hl hF hg
  rw [frontier_ball _ hR.ne'] at hp hz
  obtain ⟨Q, hQ, hH, hQz, hbound⟩ := exists_concave_sphere_barrier hp hz hε d
  let v := fun y => (-1 : ℝ) * Q y + φ z
  let B := fun y => Q y + φ z
  have hB : ContDiff ℝ 2 B := hQ.add contDiff_const
  have hdata (y : Point n) (hy : y ∈ frontier (ball x R)) : v y ≤ φ y ∧ φ y ≤ B y := by
    rw [frontier_ball _ hR.ne'] at hy
    obtain ⟨h₁, h₂⟩ := abs_le.mp (hbound y hy)
    dsimp only [v, B]
    constructor <;> linarith only [h₁, h₂]
  refine ⟨v, ⟨?_, ((continuous_const.mul hQ.continuous).add continuous_const).continuousOn,
    fun y hy => (hdata y hy).1⟩, B, hB.continuous, ?_, ?_, ?_⟩
  · apply ordinary_subsolution_rhs_of_has_hessian hF.1 hl.le isOpen_ball
    intro y hy
    refine ⟨_, ?_, (hd y (ball_subset_closedBall hy)).2⟩
    simpa only [neg_one_smul, neg_neg] using
      has_hessian_add_const (has_hessian_const_mul (hH y) (-1)) (φ z)
  · dsimp only [v]
    rw [hQz]
    ring
  · dsimp only [B]
    rw [hQz, add_comm]
  intro u hu
  let m := F (-((2*d) • (1 : Sym n)))
  have hshift : elliptic l L (fun K => F K - m) := by
    refine ⟨hF.1.1.sub continuous_const, fun A B => ?_⟩
    rw [sub_sub_sub_cancel_right]
    exact hF.1.2 A B
  have hsub := ordinary_subsolution_shift_of_rhs (m := m) hu.1
    (fun y hy => (hd y (ball_subset_closedBall hy)).1)
  have hk : IsCompact (closure (ball x R)) := by
    rw [closure_ball _ hR.ne']
    exact isCompact_closedBall _ _
  exact ordinary_subsolution_le_smooth hn hl hshift hk hsub hu.2.1
    hB.continuous.continuousOn hB.contDiffOn
    (fun y _ => ⟨_, has_hessian_add_const (hH y) (φ z), sub_nonpos.mpr le_rfl⟩)
    (fun y hy => (hu.2.2 y hy).trans (hdata y hy).2)

end EndpointFN.Foundation

end
