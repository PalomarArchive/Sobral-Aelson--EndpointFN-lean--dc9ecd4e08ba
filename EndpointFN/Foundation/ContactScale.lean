module

public import EndpointFN.Foundation.GoodScale
import EndpointFN.Foundation.ExceptionalCover
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Contact scales from local volume estimates

Nested compact sets of good contacts yield simultaneous control of the
contact aperture and the maximal average of the source. The norm constant
is uniform over the admissible exceptional volume fractions.
-/

public section

open Set Filter MeasureTheory Metric
open scoped ENNReal

namespace EndpointFN.Foundation

variable {p q A δ : ℝ}

/-- At almost every point of the unit ball one can choose an aperture at
which both a contact and the corresponding source estimate hold. -/
theorem exists_contact_scale (n : ℕ) (hq : 0 < q) (hpq : q < p) (hδ : 0 < δ)
    (hA : 1 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 ≤ ε → 16 ^ n * ε * A ^ p ≤ 1 / 2 →
      ∀ M : ℝ, 0 < M → ∀ f : Point n → ℝ, Continuous f →
      HasCompactSupport f → (∀ x, 0 ≤ f x) →
      ∀ G : ℕ → Set (Point n), (∀ k, IsCompact (G k)) →
      (∀ k, G k ⊆ closedBall 0 1) → (∀ k, G k ⊆ G (k + 1)) → (G 0).Nonempty →
      (∀ k, ∀ y ∈ G k, ∀ r : ℝ, 0 < r → r ≤ 4 →
        (∃ z ∈ ball y r, z ∉ high_average (fun x => f x ^ q) ((δ * (A ^ k * M)) ^ q)) →
        volume.real ((ball 0 1 \ G (k + 1)) ∩ closedBall y r) ≤
          ε * volume.real (ball y r)) →
      ∃ F : Point n → ℝ, Measurable F ∧ (∀ x, 0 ≤ F x) ∧
        eLpNorm F (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤
          ENNReal.ofReal C * (ENNReal.ofReal M + eLpNorm f (ENNReal.ofReal p) volume) ∧
        ∀ᵐ x ∂volume.restrict (ball 0 1), M ≤ F x ∧ ∃ k : ℕ, x ∈ G k ∧
          x ∉ high_average (fun y => f y ^ q) ((δ * (A ^ k * M)) ^ q) ∧
          A ^ k * M ≤ F x := by
  have hA0 := zero_lt_one.trans hA
  have hAp := Real.rpow_pos_of_pos hA0 p
  let ε₀ := (1 / 2) / A ^ p
  have hsmall₀ : ε₀ * A ^ p ≤ 1 / 2 := (div_mul_cancel₀ _ hAp.ne').le
  obtain ⟨C, hC, good⟩ := exists_good_scale_bound n hq hpq hδ hA hsmall₀
  refine ⟨C, hC, ?_⟩
  intro ε hε hsmall M hM f hc hs hf G hG hsub hmono hne hloc
  have hεle : 16 ^ n * ε ≤ ε₀ := (le_div_iff₀ hAp).mpr hsmall
  have hn (k : ℕ) : (G k).Nonempty := by
    induction k with
    | zero => exact hne
    | succ k ih => exact ih.mono (hmono k)
  let T (k : ℕ) := high_average (fun x => f x ^ q) ((δ * (A ^ k * M)) ^ q)
  have hqI : Integrable (fun x => f x ^ q) :=
    (hc.rpow_const fun _ => Or.inr hq.le).integrable_of_hasCompactSupport
      (hs.rpow_const hq.ne')
  have ht (k : ℕ) : volume (T k) ≠ ∞ :=
    (high_average_bound hqI (fun x => Real.rpow_nonneg (hf x) _)
      (Real.rpow_pos_of_pos (mul_pos hδ (mul_pos (pow_pos hA0 k) hM)) q)).1
  let bad (k : ℕ) := ball 0 1 \ G k
  have hr (k : ℕ) : volume.real (bad (k + 1)) ≤
      ε₀ * volume.real (bad k) + volume.real (T k) := by
    have hle := exceptional_volume_le_of_local_bound (hG k) (hn k) (hsub k) (hG (k + 1))
      (hmono k) (isOpen_high_average _ _) (ht k) hε (hloc k)
    exact hle.trans (add_le_add (mul_le_mul_of_nonneg_right hεle measureReal_nonneg) le_rfl)
  obtain ⟨F, hFm, hF0, hFp, hFg⟩ := good M hM f hc hs hf (ball 0 1) Subset.rfl bad
    (fun k => (isOpen_ball.sdiff (hG k).isClosed).measurableSet) (fun _ => sdiff_subset) hr
  refine ⟨F, hFm, hF0, hFp, ?_⟩
  filter_upwards [hFg, ae_restrict_mem (μ := volume) measurableSet_ball] with x hx hxb
  obtain ⟨hMF, k, hbad, hout, hle⟩ := hx
  exact ⟨hMF, k, by by_contra h; exact hbad ⟨hxb, h⟩, hout, hle⟩

end EndpointFN.Foundation

end
