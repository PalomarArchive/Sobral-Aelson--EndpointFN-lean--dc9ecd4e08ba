module

public import EndpointFN.Foundation.PerronRhsBasic
import EndpointFN.Foundation.TransferCover
import EndpointFN.Foundation.RhsOrder
import EndpointFN.Foundation.PucciFamily

/-! # Averaging and comparison for source corrections

A mean of nonpositive corrections with zero boundary data retains the same
original source. Adding the correction to a supersolution for the new source
then permits comparison with a subsolution for the original one.
-/

public section

open Set

namespace EndpointFN.Foundation

variable {n : ℕ} {l L : ℝ} {U : Set (Point n)}

/-- Average finitely many corrections for a common source f. The resulting
source is the arithmetic mean of the transferred sources. -/
theorem average_source_transfer (hn : 2 ≤ n) (hl : 0 < l) (hlL : l ≤ L)
    (J : ℕ) (hJ : 0 < J) (hU : IsOpen U) (f : Point n → ℝ) (g m : ℕ → Point n → ℝ)
    (hf : Continuous f) (hg : ∀ j, Continuous (g j))
    (hm : ∀ j, ContinuousOn (m j) (closure U) ∧ (∀ y, m j y ≤ 0) ∧
      (∀ y ∈ frontier U, m j y = 0) ∧
      ordinary_supersolution_rhs (pucci L l) U (m j) (fun y => -f y + g j y)) :
    ∃ M : Point n → ℝ, ContinuousOn M (closure U) ∧ (∀ y, M y ≤ 0) ∧
      (∀ y ∈ frontier U, M y = 0) ∧
      ordinary_supersolution_rhs (pucci L l) U M
        (fun y => -f y + (∑ j ∈ Finset.range J, g j y) / (J : ℝ)) := by
  let s := fun j y => -f y + g j y
  have hsum := ordinary_supersolution_max_finset_sum_rhs (by omega : 0 < n)
    hl hlL hU (Finset.range J) (m := m) (g := s)
    (fun j _ => (hm j).2.2.2) (fun j _ => (hf.neg.add (hg j)).continuousOn)
  have hJR : 0 < (J : ℝ) := by exact_mod_cast hJ
  have hmean := ordinary_supersolution_max_mul_rhs hl hlL hsum (inv_pos.mpr hJR).le
  have he : (fun y => (J : ℝ)⁻¹ * (∑ j ∈ Finset.range J, s j) y) =
      (fun y => -f y + (∑ j ∈ Finset.range J, g j y) / (J : ℝ)) := by
    funext y
    simp only [Finset.sum_apply, s, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_add, inv_mul_cancel_left₀ hJR.ne', div_eq_inv_mul]
  rw [he] at hmean
  refine ⟨_, ?_, ?_, ?_, hmean⟩
  · rw [Finset.sum_fn]
    exact continuousOn_const.mul (continuousOn_finsetSum _ fun j _ => (hm j).1)
  · intro y
    rw [Finset.sum_apply]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hJR).le
      (Finset.sum_nonpos fun j _ => (hm j).2.1 y)
  · intro y hy
    rw [Finset.sum_apply, Finset.sum_eq_zero (fun j _ => (hm j).2.2.1 y hy), mul_zero]

/-- Comparison across a change of source. The corrected supersolution M + v
has the same right-hand side as u and is bounded above by v everywhere. -/
theorem source_transfer_comparison {f g M u v : Point n → ℝ}
    (hn : 2 ≤ n) (hl : 0 < l) (hlL : l ≤ L) (hk : IsCompact (closure U))
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) (hMc : ContinuousOn M (closure U))
    (hMnonpos : ∀ y, M y ≤ 0) (hMb : ∀ y ∈ frontier U, M y = 0)
    (hM : ordinary_supersolution_rhs (pucci L l) U M (fun y => -f y + g y))
    (huc : ContinuousOn u (closure U)) (hvc : ContinuousOn v (closure U))
    (hu : ordinary_subsolution_rhs (pucci L l) U u (-f))
    (hv : ordinary_supersolution_rhs (pucci L l) U v (-g))
    (hub : ∀ y ∈ frontier U, u y ≤ 0) (hvb : ∀ y ∈ frontier U, 0 ≤ v y) :
    ∀ y ∈ closure U, u y ≤ v y := by
  have hn' : 0 < n := by omega
  have hsum := ordinary_supersolution_max_add_rhs hn' hl hlL hM hv (hf.neg.add hg) hg.neg
  have he : (fun y => -f y + g y) + (-g) = -f := by
    funext y
    simp only [Pi.add_apply, Pi.neg_apply, add_neg_cancel_right]
  rw [he] at hsum
  have hb (y) (hy : y ∈ frontier U) : u y ≤ (M + v) y := by
    rw [Pi.add_apply, hMb y hy, zero_add]
    exact (hub y hy).trans (hvb y hy)
  have hle := ordinary_rhs_comparison hn' hl hlL (in_family_pucci_max hl hlL).1 hk
    hu hsum hf.neg hf.neg huc (hMc.add hvc) (fun _ _ => le_rfl) hb
  intro y hy
  exact (hle y hy).trans (add_le_of_nonpos_left (hMnonpos y))

end EndpointFN.Foundation

end
