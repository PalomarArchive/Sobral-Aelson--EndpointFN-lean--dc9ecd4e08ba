module

public import EndpointFN.Foundation.PucciSupport
import EndpointFN.Foundation.PucciBounds

/-! # The extremal operators belong to the normalized family

Subadditivity yields the two difference inequalities of §2.
The Frobenius bound then gives continuity, so no continuity or simultaneous
diagonalization of eigenbases is needed.
-/

public section

namespace EndpointFN.Foundation

variable {n : ℕ} {l L : ℝ} {G : Sym n → ℝ}

open scoped Matrix.Norms.Frobenius in
/-- The two spectral bounds already imply the continuity in Definition 2.1. -/
theorem elliptic_of_pucci_bounds (hl : 0 ≤ l) (hL : 0 ≤ L)
    (h : ∀ X Y : Sym n,
      pucci l L (X - Y) ≤ G X - G Y ∧ G X - G Y ≤ pucci L l (X - Y)) :
    elliptic l L G := by
  have hdiff (X Y : Sym n) : G X - G Y ≤ L * n * ‖X.val - Y.val‖ :=
    (h X Y).2.trans (pucci_le_mul_frobenius hl hL (X - Y))
  have hLip : LipschitzWith ⟨L * n, mul_nonneg hL (Nat.cast_nonneg n)⟩ G := by
    apply LipschitzWith.of_dist_le_mul
    intro X Y
    rw [Real.dist_eq, dist_eq_norm]
    refine abs_sub_le_iff.mpr ⟨hdiff X Y, ?_⟩
    change G Y - G X ≤ L * n * ‖X.val - Y.val‖
    rw [norm_sub_rev]
    exact hdiff Y X
  exact ⟨hLip.continuous, h⟩

/-- Subadditivity controls the difference in the upper direction. -/
theorem pucci_max_sub_le (hlL : l ≤ L) (X Y : Sym n) :
    pucci L l X - pucci L l Y ≤ pucci L l (X - Y) := by
  apply sub_le_iff_le_add.mpr
  simpa only [sub_add_cancel] using pucci_triangle hlL (X - Y) Y

/-- Reversing the difference gives the matching lower bound. -/
theorem pucci_min_le_max_sub (hlL : l ≤ L) (X Y : Sym n) :
    pucci l L (X - Y) ≤ pucci L l X - pucci L l Y := by
  have h := pucci_max_sub_le hlL Y X
  rw [← neg_sub X Y, pucci_neg] at h
  exact neg_le_neg_iff.mp (by rwa [neg_sub])

theorem pucci_zero (pos neg : ℝ) : pucci pos neg (0 : Sym n) = 0 := by
  simpa only [zero_smul, zero_mul] using
    pucci_smul pos neg (0 : Sym n) (show 0 ≤ (0 : ℝ) from le_rfl)

/-- The maximal Pucci operator has the required sign convention and normalization. -/
theorem in_family_pucci_max (hl : 0 < l) (hlL : l ≤ L) :
    in_family l L (pucci L l : Sym n → ℝ) :=
  ⟨elliptic_of_pucci_bounds hl.le (hl.le.trans hlL) (fun X Y =>
    ⟨pucci_min_le_max_sub hlL X Y, pucci_max_sub_le hlL X Y⟩), pucci_zero L l⟩

/-- The minimal Pucci operator is the negative dual of the maximal one. -/
theorem in_family_pucci_min (hl : 0 < l) (hlL : l ≤ L) :
    in_family l L (pucci l L : Sym n → ℝ) := by
  have he : (fun X : Sym n => -pucci L l (-X)) = pucci l L :=
    funext fun X => by rw [pucci_neg, neg_neg]
  rw [← he]
  exact in_family_neg (in_family_pucci_max hl hlL)

end EndpointFN.Foundation

end
