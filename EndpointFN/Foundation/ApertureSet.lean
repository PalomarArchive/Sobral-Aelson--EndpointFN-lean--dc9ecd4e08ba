module

public import EndpointFN.Frozen.Point
import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Compact sets of contacts with bounded opening and slope -/

@[expose] public section

open MeasureTheory Set Filter Metric
open scoped RealInnerProductSpace

namespace EndpointFN.Foundation

/-- The point lies in B and the paraboloid is tested on K. An additive
tolerance allows uniform approximation of continuous functions. -/
def upper_contacts {n : ℕ} (u : Point n → ℝ) (K B : Set (Point n)) (a D e : ℝ) :
    Set (Point n) :=
  {y | y ∈ B ∧ ∃ p : Point n, ‖p‖ ≤ D ∧
    ∀ z ∈ K, u z ≤ u y + ⟪p,z-y⟫ + (a/2)*‖z-y‖^2 + e}

variable {n : ℕ} {u v : Point n → ℝ} {K B : Set (Point n)} {a b D E e d : ℝ}

theorem upper_contacts_subset : upper_contacts u K B a D e ⊆ B := fun _ hy => hy.1

theorem upper_contacts_mono (hab : a ≤ b) (hDE : D ≤ E) (hed : e ≤ d) :
    upper_contacts u K B a D e ⊆ upper_contacts u K B b E d := by
  rintro y ⟨hy,p,hp,hs⟩
  exact ⟨hy,p,hp.trans hDE,fun z hz => (hs z hz).trans (add_le_add
    (add_le_add_right (mul_le_mul_of_nonneg_right (by linarith : a/2 ≤ b/2)
      (sq_nonneg _)) _) hed)⟩

theorem upper_contacts_of_close (hBK : B ⊆ K) (h : ∀ z ∈ K, u z ≤ v z ∧ v z ≤ u z + e) :
    upper_contacts v K B a D 0 ⊆ upper_contacts u K B a D e := by
  rintro y ⟨hy,p,hp,hs⟩
  refine ⟨hy,p,hp,?_⟩
  intro z hz
  linarith only [(h z hz).1,hs z hz,(h y (hBK hy)).2]

theorem isCompact_upper_contacts (hc : ContinuousOn u K) (hB : IsCompact B)
    (hBK : B ⊆ K) (a D e : ℝ) :
    IsCompact (upper_contacts u K B a D e) := by
  let F := closedBall (0 : Point n) D
  have : CompactSpace B := isCompact_iff_compactSpace.mp hB
  have : CompactSpace F := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let S := {w : B × F | ∀ z : K, u z ≤ u w.1 + ⟪w.2.val,z.val - w.1.val⟫ +
    (a/2)*‖z.val - w.1.val‖^2 + e}
  have hp : Continuous (fun w : B × F => w.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hq : Continuous (fun w : B × F => w.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hu : Continuous (fun w : B × F => u w.1) :=
    (hc.mono hBK).domRestrict.comp continuous_fst
  have hS : IsClosed S := by
    unfold S
    rw [ofPred_forall]
    apply isClosed_iInter
    intro z
    exact isClosed_le continuous_const (((hu.add (hq.inner (continuous_const.sub hp))).add
      (continuous_const.mul ((continuous_const.sub hp).norm.pow 2))).add continuous_const)
  have he : upper_contacts u K B a D e = Set.image (fun w : B × F => w.1.val) S := by
    ext y
    constructor
    · rintro ⟨hy,p,hp',hs⟩
      exact ⟨(⟨y,hy⟩,⟨p,mem_closedBall_zero_iff.mpr hp'⟩),fun z => hs z z.property,rfl⟩
    · rintro ⟨w,hw,rfl⟩
      exact ⟨w.1.property,w.2,mem_closedBall_zero_iff.mp w.2.property,fun z hz => hw ⟨z,hz⟩⟩
  rw [he]
  exact hS.isCompact.image hp

end EndpointFN.Foundation
end
