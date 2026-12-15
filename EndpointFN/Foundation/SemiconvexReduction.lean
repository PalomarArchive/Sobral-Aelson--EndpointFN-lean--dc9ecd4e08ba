module

public import EndpointFN.Frozen.LpSolution
public import EndpointFN.Frozen.InFamily
public import EndpointFN.Foundation.PerronBasic
public import Mathlib.Analysis.Convex.Function
import EndpointFN.Foundation.SmoothABPDual
import EndpointFN.Foundation.SmoothContact
import EndpointFN.Foundation.SupConvolution
import EndpointFN.Foundation.Viscosity

/-!
# Reduction of zero-datum equivalence to the semiconvex ABP estimate

A single ABP constant for the radius must work for all semiconvex approximations,
including arbitrarily large quadratic coefficients. The smooth test is fixed
when taking the uniform limit. The sole analytic input still required by this
reduction is stated explicitly in `V3_zero_equivalence_of_semiconvex_abp`.
-/

public section

open Set Metric MeasureTheory
open scoped ContDiff

namespace EndpointFN.Foundation

/-- Transfer a fixed upper ABP constant from globally semiconvex subsolutions
on the ball to an ordinary subsolution defined on a neighborhood of its closure. -/
theorem smooth_abp_of_semiconvex {n : ℕ} {F : Sym n → ℝ} {U : Set (Point n)}
    {u : Point n → ℝ} {x : Point n} {r C : ℝ}
    (hu : ordinary_subsolution F U u) (hr : 0 < r) (hB : closedBall x r ⊆ U)
    (habp : ∀ (q : Point n → ℝ) (c : ℝ), 0 < c → ConvexOn ℝ univ q →
      ordinary_subsolution F (ball x r) (fun y => q y - c * ‖y‖ ^ 2) →
      ∀ (w : Point n → ℝ) (W : Point n → Sym n),
        ContDiff ℝ ∞ w → Continuous W → (∀ z, has_hessian w z (W z)) →
        ∀ b : ℝ, (∀ y ∈ sphere x r, (q y - c * ‖y‖ ^ 2) - w y ≤ b) →
          (q x - c * ‖x‖ ^ 2) - w x ≤ b + C * (eLpNorm (fun y => max (F (W y)) 0)
            (ENNReal.ofReal (n : ℝ)) (volume.restrict (ball x r))).toReal) :
    ∀ (w : Point n → ℝ) (W : Point n → Sym n),
      ContDiff ℝ ∞ w → Continuous W → (∀ z, has_hessian w z (W z)) →
      ∀ b : ℝ, (∀ y ∈ sphere x r, u y - w y ≤ b) →
        u x - w x ≤ b + C * (eLpNorm (fun y => max (F (W y)) 0)
          (ENNReal.ofReal (n : ℝ)) (volume.restrict (ball x r))).toReal := by
  intro w W hw hW hWH b hb
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨q, c, hc, hq, hclose, hs⟩ := exists_semiconvex_subsolution hu hr hB hε
  have hb' : ∀ y ∈ sphere x r, (q y - c * ‖y‖ ^ 2) - w y ≤ b + ε := by
    intro y hy
    linarith only [(hclose y (sphere_subset_closedBall hy)).2, hb y hy]
  have h := habp q c hc hq hs w W hw hW hWH (b + ε) hb'
  rw [add_right_comm] at h
  exact (sub_le_sub (hclose x (mem_closedBall_self hr.le)).1 le_rfl).trans h

/-- Conditional assembly of the zero-equivalence statement. The
premise is the semiconvex estimate against smooth tests, uniform in the
subsolution and test. The proof first obtains exponent n and then raises it. -/
theorem V3_zero_equivalence_of_semiconvex_abp
    (habp : ∀ (n : ℕ) (l L : ℝ), 2 ≤ n → 0 < l → l ≤ L →
      ∀ F : Sym n → ℝ, elliptic l L F →
      ∀ r : ℝ, 0 < r → ∃ C : ℝ, 0 ≤ C ∧
        ∀ (x : Point n) (q : Point n → ℝ) (c : ℝ), 0 < c → ConvexOn ℝ univ q →
          ordinary_subsolution F (ball x r) (fun y => q y - c * ‖y‖ ^ 2) →
          ∀ (w : Point n → ℝ) (W : Point n → Sym n),
            ContDiff ℝ ∞ w → Continuous W → (∀ z, has_hessian w z (W z)) →
            ∀ b : ℝ, (∀ y ∈ sphere x r, (q y - c * ‖y‖ ^ 2) - w y ≤ b) →
              (q x - c * ‖x‖ ^ 2) - w x ≤ b + C * (eLpNorm (fun y => max (F (W y)) 0)
                (ENNReal.ofReal (n : ℝ)) (volume.restrict (ball x r))).toReal) :
    ∀ (n : ℕ) (l L p : ℝ), 2 ≤ n → 0 < l → l ≤ L → (n : ℝ) ≤ p →
    ∀ F : Sym n → ℝ, in_family l L F →
    ∀ U : Set (Point n), IsOpen U → ∀ u : Point n → ℝ,
      lp_solution p F U u (fun _ => 0) ↔ homogeneous_solution F U u := by
  intro n l L p hn hl hlL hp F hF U _ u
  refine ⟨homogeneous_of_lp_zero hF.1.1, fun hu => ?_⟩
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  apply lp_solution_mono _ hp
  apply lp_solution_zero_of_smooth_abp hn₁ hF hl.le (hl.le.trans hlL) hu
  intro G z hG hz x r hr hB
  obtain ⟨C, hC, hball⟩ := habp n l L hn hl hlL G hG.1 r hr
  exact ⟨C, hC, smooth_abp_of_semiconvex hz hr hB (hball x)⟩

end EndpointFN.Foundation

end
