module

public import EndpointFN.Cartan.Candidate
public import EndpointFN.Frozen.ClassicalSource
public import EndpointFN.Frozen.Elliptic
import EndpointFN.Cartan.TraceLipschitz
import EndpointFN.Cartan.Separation
import EndpointFN.Cartan.Operator
import EndpointFN.Foundation.Hessian

/-! # A genuine smooth punctured solution of degree three halves

All the hypotheses in Proposition 7.1 hold for one and the same operator
and profile. The operator is constructed on all symmetric matrices.
-/

public section
open EndpointFN Set Metric
open scoped RealInnerProductSpace ContDiff
namespace EndpointFN.Cartan

theorem cartan_solution {n : ℕ} (hn : 2 ≤ n) (E : Point n →L[ℝ] Mat)
    (hE : ∀ x, (E x).IsHermitian ∧ (E x).trace = 0)
    (hip : ∀ x y, (E x * E y).trace.re = ⟪x,y⟫)
    (hsurj : ∀ M : Mat, M.IsHermitian → M.trace = 0 → ∃ x, E x = M) :
    ∃ L : ℝ, 1 ≤ L ∧ ∃ F : Sym n → ℝ, elliptic 1 L F ∧
      (∀ (t : ℝ) (X : Sym n), 0 < t → F (t • X) = t * F X) ∧
      let V := ball (0 : Point n) 1 \ {0}
      let h := candidate E
      (∃ x ∈ V, h x ≠ 0) ∧ ContDiffOn ℝ ∞ h V ∧
      classical_source F V h (fun _ => 0) ∧
      ∀ (t : ℝ) (x : Point n), 0 < t → x ∈ V → t • x ∈ V →
        h (t • x) = t ^ (1 + (1/2 : ℝ)) * h x := by
  have hU : IsOpen ({0}ᶜ : Set (Point n)) := isClosed_singleton.isOpen_compl
  have hc : ContDiffOn ℝ 2 (candidate E) ({0}ᶜ : Set (Point n)) :=
    fun x hx => ((candidate_smooth E (x := x) hx).of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)).contDiffWithinAt
  obtain ⟨H,_,hh⟩ := Foundation.exists_continuous_hessian hU hc
  have hH : ∀ x ≠ 0, has_hessian (candidate E) x (H x) := fun x hx => hh x hx
  have htrace := trace_lipschitz (fun _ hx => candidate_smooth E hx) hH
  obtain ⟨L,hL,F,hF,hpos,hzero⟩ := exists_elliptic_for_hessian (α := 1/2) hn htrace
    ⟨1/16,by norm_num,candidate_separation E hE hip hsurj hH⟩ (candidate_hessian_scale E hH)
  refine ⟨L,hL,F,hF,hpos,candidate_nonzero E hsurj,?_,?_,?_⟩
  · exact fun x hx => (candidate_smooth E (x := x) hx.2).contDiffWithinAt
  · exact ⟨isOpen_ball.sdiff isClosed_singleton,
      fun x hx => ⟨H x,hH x hx.2,(hzero x hx.2).symm⟩⟩
  · exact fun _ x ht _ _ => candidate_smul E ht x

end EndpointFN.Cartan
end
