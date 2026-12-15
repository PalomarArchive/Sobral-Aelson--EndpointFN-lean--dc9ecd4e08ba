module

public import EndpointFN.Foundation.QuadraticScale
public import EndpointFN.Foundation.ContactBarrier

/-! # Strong barriers from local estimates for contact sets

The volume estimate and the pointwise bounds for contacts at controlled
source average are combined here. All constants preceding the choice of
data are uniform in the initial aperture and the exceptional fraction.
-/

public section

open Set MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace

namespace EndpointFN.Foundation

variable {l L p q A δ C K : ℝ}

private theorem contact_cost_le {M D : ℝ} {X Y : ℝ≥0∞}
    (hK : 0 < K) (hD : 0 < D) (hM : M ≤ K * Y.toReal) :
    ENNReal.ofReal D * (ENNReal.ofReal M + X) ≤
      ENNReal.ofReal (max K (D * max 1 K)) * (X + Y) := by
  have hm : ENNReal.ofReal M ≤ ENNReal.ofReal (max 1 K) * Y := by
    refine (ENNReal.ofReal_le_ofReal hM).trans ?_
    rw [ENNReal.ofReal_mul hK.le]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) ENNReal.ofReal_toReal_le
  have hx : X ≤ ENNReal.ofReal (max 1 K) * X := by
    simpa only [one_mul] using
      (mul_le_mul' (ENNReal.one_le_ofReal.mpr (le_max_left 1 K)) (le_refl X))
  refine (mul_le_mul_right (add_le_add hm hx) (ENNReal.ofReal D)).trans ?_
  rw [← mul_add, add_comm Y X, ← mul_assoc, ← ENNReal.ofReal_mul hD.le]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _)) le_rfl

/-- Local estimates on nested compact sets of contacts give the strong
barrier estimates needed to pass to general Lᵖ data. -/
theorem strong_barrier_of_local_contact_estimates (n : ℕ) (hp : 1 ≤ p)
    (hl : 0 < l) (hlL : l ≤ L) (hq : 0 < q) (hpq : q < p)
    (hδ : 0 < δ) (hA : 1 < A) (hC : 1 ≤ C) (hK : 0 < K) :
    ∃ B : ℝ, 0 < B ∧ ∀ ε : ℝ, 0 ≤ ε → 16 ^ n * ε * A ^ p ≤ 1 / 2 →
      ∀ M : ℝ, 0 < M → ∀ f : Point n → ℝ, Continuous f →
      HasCompactSupport f → (∀ x, 0 ≤ f x) → M ≤ K * (eLpNorm f n volume).toReal →
      ∀ G : ℕ → Set (Point n), (∀ k, IsCompact (G k)) →
      (∀ k, G k ⊆ closedBall 0 1) → (∀ k, G k ⊆ G (k + 1)) → (G 0).Nonempty →
      (∀ k, ∀ y ∈ G k, ∀ r : ℝ, 0 < r → r ≤ 4 →
        (∃ z ∈ ball y r, z ∉ high_average (fun x => f x ^ q) ((δ * (A ^ k * M)) ^ q)) →
        volume.real ((ball 0 1 \ G (k + 1)) ∩ closedBall y r) ≤
          ε * volume.real (ball y r)) →
      ∀ v : Point n → ℝ, ContinuousOn v (closedBall 0 2) →
      (∀ x ∈ closedBall 0 1, 0 ≤ v x ∧ v x ≤ K * (eLpNorm f n volume).toReal) →
      ordinary_supersolution_rhs (pucci L l) (ball 0 4096) v (-f) →
      (∀ k, ∀ x ∈ G k, x ∈ ball 0 1 →
        x ∉ high_average (fun y => f y ^ q) ((δ * (A ^ k * M)) ^ q) →
        ∃ a : Point n, ‖a‖ ≤ C * (A ^ k * M) ∧
          (∀ y ∈ ball x 2, -((A ^ k * M) / 2) * ‖y - x‖ ^ 2 ≤ v y - v x - ⟪a, y - x⟫) ∧
          (∀ r : ℝ, 0 < r → r ≤ 1 → ∀ y ∈ closedBall x r,
            v y - v x - ⟪a, y - x⟫ ≤ C * (A ^ k * M) * r ^ 2)) →
      ∃ (w : Point n → ℝ) (d : Fin n → Point n → ℝ) (H : Point n → Sym n),
        ContinuousOn w (closedBall 0 1) ∧
        (∀ x ∈ closedBall 0 1, 0 ≤ w x ∧ w x ≤ B * (eLpNorm f n volume).toReal) ∧
        (∀ i, weak_partial (ball 0 1) w (d i) i) ∧
        (∀ i j, weak_partial (ball 0 1) (d i) (fun x => (H x).val i j) j) ∧
        (∀ i, eLpNorm (d i) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤
          ENNReal.ofReal B * (eLpNorm f (ENNReal.ofReal p) volume + eLpNorm f n volume)) ∧
        (∀ i j, eLpNorm (fun x => (H x).val i j) (ENNReal.ofReal p)
          (volume.restrict (ball 0 1)) ≤
          ENNReal.ofReal B * (eLpNorm f (ENNReal.ofReal p) volume + eLpNorm f n volume)) ∧
        (∀ᵐ x ∂volume.restrict (ball 0 1), pucci L l (H x) ≤ -f x) := by
  obtain ⟨D, hD, hctrl⟩ := exists_controlled_quadratic_contacts n hq hpq hδ hA hC
  let J := max K (D * max 1 K)
  have hKJ : K ≤ J := le_max_left _ _
  have hJ := hK.trans_le hKJ
  refine ⟨10 * J, mul_pos (by norm_num) hJ, ?_⟩
  intro ε hε hsmall M hM f hc hs hf hMb G hG hsub hmono hne hloc v hv hvb hu hcontact
  obtain ⟨F, d, _, _, hFp, hFg⟩ :=
    hctrl ε hε hsmall M hM f hc hs hf G hG hsub hmono hne hloc v hcontact
  exact strong_barrier_of_quadratic_contacts hp hl hlL hJ one_pos le_rfl hc hs
    (ball_subset_ball (by norm_num)) hu hv
    (fun x hx => ⟨(hvb x hx).1, (hvb x hx).2.trans
      (mul_le_mul_of_nonneg_right hKJ ENNReal.toReal_nonneg)⟩)
    (hFp.trans (contact_cost_le hK hD hMb)) hFg

end EndpointFN.Foundation

end
