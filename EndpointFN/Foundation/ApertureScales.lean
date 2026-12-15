module

public import EndpointFN.Frozen.Point

/-! # A finite choice of contact openings -/

public section

open Filter
open scoped Topology

namespace EndpointFN.Foundation

/-- The number of comparisons and their ratio are independent of the
semiconvexity constant and the radius. -/
theorem exists_aperture_scales (n : ℕ) {c ε : ℝ} (hc : 0 ≤ c) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ J : ℕ, ∀ (V : ℕ → ℝ) (W : ℝ),
      0 < W → (∀ k, 0 ≤ V k) → (∀ k, V k ≤ V 0) →
      (∀ k < J, (1-δ)^n * W ≤
        (1+c*δ)^n * V (k+1) + (1+c)^n * (V k - V (k+1))) →
      (1-ε)*W ≤ V 0 := by
  let f := fun d : ℝ => (1-d)^n - (1+c*d)^n * (1-ε)
  have hf : Continuous f := by unfold f; fun_prop
  have h0 : 0 < f 0 := by simpa [f] using he
  obtain ⟨δ,hδ,hδ',hpos⟩ := ((eventually_lt_nhds (zero_lt_one : (0:ℝ)<1)).and
    ((hf.tendsto 0).eventually (lt_mem_nhds h0))).exists_gt
  change 0 < f δ at hpos
  obtain ⟨J,hJ⟩ := exists_nat_gt ((1+c)^n / f δ)
  refine ⟨δ,hδ,hδ',J,?_⟩
  intro V W hW hn hm hs
  by_contra! h
  have h₁ (k) (hk : k ∈ Finset.range J) :
      f δ * W ≤ (1+c)^n * (V k - V (k+1)) := by
    have hv := mul_le_mul_of_nonneg_left ((hm (k+1)).trans h.le)
      (by positivity : 0 ≤ (1+c*δ)^n)
    unfold f
    linarith only [hs k (Finset.mem_range.mp hk),hv]
  have hsum := Finset.sum_le_sum h₁
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.mul_sum,
    Finset.sum_range_sub'] at hsum
  have hb := mul_lt_mul_of_pos_right ((div_lt_iff₀ hpos).mp hJ) hW
  have hv := mul_le_mul_of_nonneg_left
    (show V 0 - V J ≤ W by nlinarith only [h,hn J,mul_pos he hW])
    (by positivity : 0 ≤ (1+c)^n)
  linarith only [hsum,hb,hv]

end EndpointFN.Foundation
end
