module

public import EndpointFN.Cartan.Candidate
import EndpointFN.Cartan.Normalized
import EndpointFN.Cartan.Spectral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Positive directional separation for every ordered pair

The test direction is orthogonal to the difference and to the sum of
the two input directions. The normalized cubic derivative loses at most
three quarters of the spectral lower bound.
-/

public section
open EndpointFN
open scoped RealInnerProductSpace
namespace EndpointFN.Cartan

variable {n : ℕ} (E : Point n →L[ℝ] Mat) {H : Point n → Sym n}

private theorem recover_orthogonal {u v z : Point n} {a b : ℝ} (hab : 0 < a + b)
    (hw : ⟪a • u - b • v,z⟫ = 0) (hs : ⟪u + v,z⟫ = 0) :
    ⟪u,z⟫ = 0 ∧ ⟪v,z⟫ = 0 := by
  rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left] at hw
  rw [inner_add_left] at hs
  have hu : (a+b) * ⟪u,z⟫ = 0 := by linarith only [hw,congrArg (b * ·) hs]
  have h₁ := (mul_eq_zero.mp hu).resolve_left hab.ne'
  exact ⟨h₁, by rwa [h₁,zero_add] at hs⟩

theorem candidate_separation
    (hE : ∀ x, (E x).IsHermitian ∧ (E x).trace = 0)
    (hip : ∀ x y, (E x * E y).trace.re = ⟪x,y⟫)
    (hsurj : ∀ M : Mat, M.IsHermitian → M.trace = 0 → ∃ x, E x = M)
    (hH : ∀ y ≠ 0, has_hessian (candidate E) y (H y))
    (u v : Point n) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ z : Point n, ‖z‖ = 1 ∧
      (1/16 : ℝ) * ‖a • u - b • v‖ ≤ z.ofLp ⬝ᵥ (a • H u - b • H v).val.mulVec z.ofLp := by
  rcases (add_nonneg ha hb).eq_or_lt with hsum|hsum
  · have ha₀ : a = 0 := by linarith
    have hb₀ : b = 0 := by linarith
    exact ⟨u,hu,by simp [ha₀,hb₀]⟩
  let w := a • u - b • v
  obtain ⟨d,hd,hnorm,hwit,hbound⟩ := exists_spectral_bound (E w) (hE _).1 (hE _).2
  obtain ⟨Z,hZ,ht,hunit,hw,hs,hdZ⟩ := hwit (E (u + v))
  obtain ⟨z,rfl⟩ := hsurj Z hZ ht
  rw [hip,real_inner_self_eq_norm_sq] at hunit hnorm
  rw [hip] at hw hs
  have hz : ‖z‖ = 1 := by nlinarith only [hunit,norm_nonneg z]
  have hwd : ‖w‖ ≤ 4*d := by nlinarith only [hnorm,hd,norm_nonneg w]
  have h₁ := normalized_difference E hE hip hu hv a b d hd hbound
  obtain ⟨huz,hvz⟩ := recover_orthogonal hsum hw hs
  have hu₀ := norm_pos_iff.mp (show 0 < ‖u‖ by rw [hu]; norm_num)
  have hv₀ := norm_pos_iff.mp (show 0 < ‖v‖ by rw [hv]; norm_num)
  have h₂ := candidate_directional E hu hz huz (hH u hu₀)
  have h₃ := candidate_directional E hv hz hvz (hH v hv₀)
  simp only [w, map_sub,map_smul,sub_mul,Matrix.smul_mul,Matrix.trace_sub,Matrix.trace_smul,
    Complex.sub_re,Complex.smul_re,smul_eq_mul] at hdZ
  refine ⟨z,hz,?_⟩
  change 1/16 * ‖w‖ ≤ z.ofLp ⬝ᵥ (a • (H u).val - b • (H v).val).mulVec z.ofLp
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,dotProduct_sub,
    dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,h₂,h₃]
  linarith only [hdZ,h₁,hwd]

end EndpointFN.Cartan
end
