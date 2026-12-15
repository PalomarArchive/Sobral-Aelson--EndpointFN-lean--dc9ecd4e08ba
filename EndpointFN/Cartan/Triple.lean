module

public import EndpointFN.Cartan.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Scalar estimates for traceless triples

The negative minimum controls all three coordinates. For a unit triple,
the cubic trace identity bounds each coefficient of the corrected square
by one half.
-/

public section

namespace EndpointFN.Cartan

/-- Choose the negative of the least coordinate. The other two sum to it. -/
theorem triple_minimum (w : Fin 3 → ℝ) (ht : ∑ i, w i = 0) :
    ∃ d : ℝ, 0 ≤ d ∧ (∑ i, w i ^ 2) ≤ 12*d^2 ∧
      (∀ i, -d ≤ w i) ∧ ∃ i j : Fin 3, i ≠ j ∧ w i + w j = d := by
  obtain ⟨k, _, hmin⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
  let d := -w k
  have hlo (i : Fin 3) : -d ≤ w i := by
    simpa only [d, neg_neg] using hmin i (Finset.mem_univ _)
  rw [Fin.sum_univ_three] at ht
  have hd : 0 ≤ d := by linarith only [ht, hlo 0, hlo 1, hlo 2]
  have hup (i : Fin 3) : w i ≤ 2*d := by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      linarith only [ht, hlo 0, hlo 1, hlo 2]
  refine ⟨d, hd, ?_, hlo, ?_⟩
  · have hs (i : Fin 3) : w i ^ 2 ≤ (2*d)^2 := by
      have ha : |w i| ≤ 2*d := abs_le.mpr
        ⟨by linarith only [hd, hlo i], hup i⟩
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [Fin.sum_univ_three]
    linarith only [hs 0, hs 1, hs 2]
  unfold d
  fin_cases k
  · exact ⟨1, 2, by decide, by change w 1 + w 2 = -w 0; linarith only [ht]⟩
  · exact ⟨0, 2, by decide, by change w 0 + w 2 = -w 1; linarith only [ht]⟩
  · exact ⟨0, 1, by decide, by change w 0 + w 1 = -w 2; linarith only [ht]⟩

private theorem triple_cube (a b c : ℝ) (ht : a+b+c = 0) (hs : a^2+b^2+c^2 = 1) :
    a^3+b^3+c^3 = 3*a^3 - 3/2*a := by
  have hc : c = -a-b := by linarith only [ht]
  calc
    _ = 3*a^3 - 3/2*a*(a^2+b^2+c^2) := by rw [hc]; ring
    _ = _ := by rw [hs, mul_one]

theorem triple_characteristic (u : Fin 3 → ℝ)
    (ht : ∑ i, u i = 0) (hs : ∑ i, u i^2 = 1) (i : Fin 3) :
    ∑ j, u j^3 = 3*(u i)^3 - 3/2*u i := by
  rw [Fin.sum_univ_three] at ht hs ⊢
  fin_cases i
  · exact triple_cube _ _ _ ht hs
  · change _ = 3*(u 1)^3 - 3/2*u 1
    rw [add_comm (u 0^3) (u 1^3)]
    exact triple_cube _ _ _ (by linarith only [ht]) (by linarith only [hs])
  · change _ = 3*(u 2)^3 - 3/2*u 2
    rw [add_comm _ (u 2^3), ← add_assoc]
    exact triple_cube _ _ _ (by linarith only [ht]) (by linarith only [hs])

/-- The diagonal of a traceless matrix with lower bound −d can be used
against any traceless unit triple. -/
theorem triple_corrected_bound (u x : Fin 3 → ℝ) {d : ℝ}
    (ht : ∑ i, u i = 0) (hs : ∑ i, u i^2 = 1)
    (hx : ∑ i, x i = 0) (hlo : ∀ i, -d ≤ x i) :
    (∑ i, u i ^ 2 * x i) - (2/3)*(∑ i, u i^3)*(∑ i, u i*x i) ≤ d/2 := by
  let c := (2/3)*(∑ i, u i^3)
  let v := fun i => 1/2 - (u i ^ 2 - c * u i)
  have hv (i) : 0 ≤ v i := by
    unfold v c
    rw [triple_characteristic u ht hs i]
    nlinarith only [sq_nonneg (2*(u i)^2-1)]
  have hsum : ∑ i, v i = 1/2 := by
    unfold v
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ht, hs]
    norm_num
  change _ - c * _ ≤ _
  calc
    _ = ∑ i, (u i ^ 2 * x i - c * (u i * x i)) := by
      rw [Finset.mul_sum, Finset.sum_sub_distrib]
    _ ≤ ∑ i, (1/2 * x i + d * v i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h := mul_nonneg (hv i) (neg_le_iff_add_nonneg.mp (hlo i))
      unfold v at h ⊢
      linarith only [h]
    _ = d/2 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum, hx]
      ring

end EndpointFN.Cartan

end
