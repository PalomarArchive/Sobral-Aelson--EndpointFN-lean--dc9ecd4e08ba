module

public import EndpointFN.Frozen.Elliptic
import EndpointFN.Foundation.PucciFamily

/-! # A homogeneous elliptic operator vanishing on a cone

For a cone on which every directed difference has nonnegative upper Pucci
value, take the infimum of all translates of the upper Pucci operator.
The lower Pucci bound makes this infimum finite without a compactness
assumption. Dilation permutes the index set for each positive scale.
-/

public section

open Set EndpointFN EndpointFN.Foundation

namespace EndpointFN.Cartan

/-- Extend zero on a cone of symmetric matrices to a positively homogeneous
operator with prescribed ellipticity constants. -/
theorem exists_elliptic_extension {n : ℕ} {L : ℝ} {S : Set (Sym n)}
    (hL : 1 ≤ L) (hzero : 0 ∈ S)
    (hscale : ∀ (t : ℝ), 0 < t → ∀ A ∈ S, t • A ∈ S)
    (hsep : ∀ A ∈ S, ∀ B ∈ S, 0 ≤ pucci L 1 (A - B)) :
    ∃ F : Sym n → ℝ, elliptic 1 L F ∧
      (∀ (t : ℝ) (X : Sym n), 0 < t → F (t • X) = t * F X) ∧
      ∀ A ∈ S, F A = 0 := by
  let T := fun X : Sym n => {r : ℝ | ∃ A ∈ S, pucci L 1 (X - A) = r}
  let F := fun X => sInf (T X)
  have hne (X : Sym n) : (T X).Nonempty := ⟨_, 0, hzero, rfl⟩
  have hb (X : Sym n) : BddBelow (T X) := by
    refine ⟨pucci 1 L X, ?_⟩
    rintro _ ⟨A, hA, rfl⟩
    have h := pucci_min_le_max_sub hL (X - A) (0 - A)
    rw [sub_sub_sub_cancel_right, sub_zero] at h
    exact h.trans (sub_le_self _ (hsep 0 hzero A hA))
  have hu (X : Sym n) (A) (hA : A ∈ S) : F X ≤ pucci L 1 (X - A) :=
    csInf_le (hb X) ⟨A, hA, rfl⟩
  have hl (X : Sym n) (b : ℝ) (h : ∀ A ∈ S, b ≤ pucci L 1 (X - A)) : b ≤ F X := by
    apply le_csInf (hne X)
    rintro _ ⟨A, hA, rfl⟩
    exact h A hA
  have hdiff (X Y : Sym n) : F X - F Y ≤ pucci L 1 (X - Y) := by
    apply sub_le_comm.mpr
    apply hl
    intro A hA
    have h := pucci_max_sub_le hL (X - A) (Y - A)
    rw [sub_sub_sub_cancel_right] at h
    exact sub_le_comm.mp ((sub_le_sub_right (hu X A hA) _).trans h)
  refine ⟨F, elliptic_of_pucci_bounds zero_le_one (zero_le_one.trans hL) ?_, ?_, ?_⟩
  · intro X Y
    refine ⟨?_, hdiff X Y⟩
    have h := hdiff Y X
    rw [← neg_sub X Y, pucci_neg, ← neg_sub (F X) (F Y)] at h
    exact neg_le_neg_iff.mp h
  · intro t X ht
    apply le_antisymm
    · apply (div_le_iff₀' ht).mp
      apply hl
      intro A hA
      have h := hu (t • X) _ (hscale t ht A hA)
      rw [← smul_sub, pucci_smul _ _ _ ht.le] at h
      exact (div_le_iff₀' ht).mpr h
    · apply hl
      intro A hA
      have h := mul_le_mul_of_nonneg_left (hu X _ (hscale _ (inv_pos.mpr ht) A hA)) ht.le
      rwa [← pucci_smul _ _ _ ht.le, smul_sub, smul_inv_smul₀ ht.ne'] at h
  · intro A hA
    refine le_antisymm ?_ (hl _ _ (hsep A hA))
    simpa only [sub_self, pucci_zero] using hu A A hA

end EndpointFN.Cartan

end
