module

public import EndpointFN.Cartan.Solution
public import EndpointFN.Frozen.LocalLp
public import EndpointFN.Frozen.LocalWeakLp
import EndpointFN.Cartan.FixedDimension
import EndpointFN.Frozen.SingularProfileTest

/-! # A concrete application of Proposition 7.1 in eight dimensions

The real coordinates identify Euclidean space isometrically with the
traceless Hermitian matrices of size three. The test exponent is 16.
Every source in each conclusion is selected once for that power m.
-/

public section
open EndpointFN Set Metric
open scoped ContDiff RealInnerProductSpace
namespace EndpointFN.Cartan

theorem singular_profile_in_eight_dimensions :
    ∃ E : Point 8 →L[ℝ] Mat,
      (∀ x, (E x).IsHermitian ∧ (E x).trace = 0) ∧
      (∀ x y, (E x * E y).trace.re = ⟪x,y⟫) ∧
      (∀ M : Mat, M.IsHermitian → M.trace = 0 → ∃ x, E x = M) ∧
    ∃ L : ℝ, 1 ≤ L ∧ ∃ F : Sym 8 → ℝ, elliptic 1 L F ∧
      (∀ (t : ℝ) (X : Sym 8), 0 < t → F (t • X) = t * F X) ∧
      let U := ball (0 : Point 8) 1
      let V := U \ {0}
      let h := candidate E
      (∃ x ∈ V, h x ≠ 0) ∧ ContDiffOn ℝ ∞ h V ∧
      classical_source F V h (fun _ => 0) ∧
      (∀ (t : ℝ) (x : Point 8), 0 < t → x ∈ V → t • x ∈ V →
        h (t • x) = t ^ (1 + (1/2 : ℝ)) * h x) ∧
      (∀ φ : ℝ → ℝ, ContDiffOn ℝ 2 φ (Ioo (0 : ℝ) 1) →
        (∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ φ r) →
        ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
        ∀ x ∈ V, ‖x‖ < δ →
          ∃ H : Sym 8, has_hessian (fun y => h y * φ ‖y‖) x H ∧
            |F H| ≤ C * (‖x‖ ^ (1/2 : ℝ) * |deriv φ ‖x‖| +
              ‖x‖ ^ (1 + (1/2 : ℝ)) * |deriv (deriv φ) ‖x‖|)) ∧
      ∀ m : ℝ,
        let v := fun x => h x * (1 + Real.log (1 / ‖x‖)) ^ m
        let w := fun x => h x * Real.log (1 + Real.log (1 / ‖x‖)) ^ m
        ∃ g k : Point 8 → ℝ,
          classical_source F V v g ∧ classical_source F V w k ∧
          (∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
            ∀ x ∈ V, ‖x‖ < δ →
              let b := 1 + Real.log (1 / ‖x‖)
              |g x| ≤ C * ‖x‖ ^ ((1/2 : ℝ) - 1) * b ^ (m - 1) ∧
              |k x| ≤ C * ‖x‖ ^ ((1/2 : ℝ) - 1) * Real.log b ^ (m - 1) / b) ∧
          (m = 1 → local_weak_lp 16 U g ∧ ¬ local_lp 16 U g) ∧
          (1 < m → ¬ local_weak_lp 16 U g) ∧ local_lp 16 U k ∧
          (0 < m →
            let w₀ := ({0}ᶜ : Set (Point 8)).indicator w
            w₀ 0 = 0 ∧ HasGradientAt w₀ 0 0 ∧
              ∀ M ε : ℝ, 0 < ε → ∃ x ∈ V, ‖x‖ < ε ∧
                M < |w₀ x| / ‖x‖ ^ (1 + (1/2 : ℝ))) := by
  obtain ⟨E,hE,hip,hsurj⟩ := parametrization_eight
  obtain ⟨L,hL,F,hF,hpos,hne,hh,heq,hhom⟩ :=
    cartan_solution (by norm_num) E hE hip hsurj
  obtain ⟨hS,_,hlog⟩ := EndpointFN.singular_profile_test 8 1 L (1/2)
    (by norm_num) zero_lt_one hL (by norm_num) (by norm_num) F hF hpos
    (candidate E) hne hh heq hhom
  rw [show (↑(8 : ℕ) : ℝ) / (1 - 1/2) = 16 by norm_num] at hlog
  refine ⟨E,hE,hip,hsurj,L,hL,F,hF,hpos,hne,hh,heq,hhom,hS,?_⟩
  intro m v w
  exact hlog m v w (fun _ _ => rfl) (fun _ _ => rfl)

end EndpointFN.Cartan
end
