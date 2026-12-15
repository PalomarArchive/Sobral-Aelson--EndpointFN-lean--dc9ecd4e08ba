module

public import EndpointFN.Frozen.Elliptic
public import EndpointFN.Frozen.HasHessian
public import EndpointFN.Frozen.SobolevTest
import EndpointFN.Foundation.MollificationOperator
import EndpointFN.Foundation.Maximum
import EndpointFN.Foundation.PerronTranslation
import EndpointFN.Foundation.Pucci
import EndpointFN.Foundation.Quadratic
import EndpointFN.Foundation.SmoothTest
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Algebra.Order.Star.Real

/-!
# From smooth ABP estimates to upper Sobolev contact exclusion

This is a reduction for the zero-datum equation. A small positive centered quadratic keeps the
operator nonpositive almost everywhere and creates a strict boundary gap.
Only after fixing the ball and its ABP constant do we choose the accuracy of
the smooth approximation. The smooth ABP estimate remains an explicit premise.
-/

public section

open MeasureTheory Set Metric Filter
open scoped ContDiff Topology

namespace EndpointFN.Foundation

variable {n : ℕ} {p l L ε : ℝ} {U V : Set (Point n)} {x : Point n}
  {F : Sym n → ℝ} {u v : Point n → ℝ} {H W : Point n → Sym n}

/-- The smooth centered perturbation has the same constant Hessian at every point. -/
theorem sobolev_test_add_centered_quadratic (hv : sobolev_test p V v H)
    (x : Point n) (c : ℝ) :
    sobolev_test p V (fun y => v y + c * ‖y - x‖ ^ 2)
      (fun y => H y + (2 * c) • (1 : Sym n)) := by
  apply sobolev_test_add hv
  apply sobolev_test_of_contDiffOn hv.1 hv.2.1
  · exact (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)).contDiffOn
  · intro y _
    simpa only [sub_add_cancel] using
      has_hessian_translate (has_hessian_quadratic c (y - x)) x

/-- The upper ellipticity coefficient controls the rise under a positive identity shift. -/
theorem elliptic_add_identity_le (hF : elliptic l L F) (X : Sym n)
    {c : ℝ} (hc : 0 ≤ c) :
    F (X + c • (1 : Sym n)) - F X ≤ L * (c * (n : ℝ)) := by
  have hi : ((c • (1 : Sym n)).val).PosSemidef := Matrix.PosSemidef.one.smul hc
  have h := (elliptic_add_bounds hF X hi).2
  change _ ≤ L * Matrix.trace (c • (1 : Matrix (Fin n) (Fin n) ℝ)) at h
  rwa [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at h

/-- For a nonpositive original residual the positive part of the smoothed residual
is dominated by the approximation error, also after restricting to a smaller set. -/
theorem eLpNorm_posPart_le_of_nonpos (hF : Continuous F) (hW : Continuous W)
    {B K : Set (Point n)} (hBK : B ⊆ K) (hH : ∀ᵐ y ∂volume.restrict B, F (H y) ≤ 0)
    (q : ENNReal) :
    eLpNorm (fun y => max (F (W y)) 0) q (volume.restrict B) ≤
      eLpNorm (fun y => F (W y) - F (H y)) q (volume.restrict K) := by
  apply le_trans _ (eLpNorm_mono_measure _ (Measure.restrict_mono hBK le_rfl))
  apply eLpNorm_mono_ae ((hF.comp hW).max continuous_const).aestronglyMeasurable
  filter_upwards [hH] with y hy
  simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (le_max_right (F (W y)) 0)]
  have hle : F (W y) ≤ F (W y) - F (H y) := le_sub_iff_add_le.mpr (add_le_of_nonpos_right hy)
  exact max_le (hle.trans (le_abs_self _)) (abs_nonneg _)

/-- If smooth comparison on each closed interior ball has a constant independent
of the smooth test, then strict Sobolev upper contacts are impossible. -/
theorem not_isLocalMaxOn_of_smooth_abp (hp : 1 ≤ p) (hF : elliptic l L F)
    (hl : 0 ≤ l) (hL : 0 ≤ L)
    (habp : ∀ (x : Point n) (r : ℝ), 0 < r → closedBall x r ⊆ U →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : Point n → ℝ) (W : Point n → Sym n),
        ContDiff ℝ ∞ w → Continuous W → (∀ z, has_hessian w z (W z)) →
        ∀ b : ℝ, (∀ y ∈ sphere x r, u y - w y ≤ b) →
          u x - w x ≤ b + C * (eLpNorm (fun y => max (F (W y)) 0)
            (ENNReal.ofReal p) (volume.restrict (ball x r))).toReal)
    (hVU : V ⊆ U) (hv : sobolev_test p V v H) (hε : 0 < ε)
    (hb : ∀ᵐ y ∂volume.restrict V, F (H y) ≤ -ε) (hx : x ∈ V) :
    ¬ IsLocalMaxOn (u - v) V x := by
  intro hm
  have hmax : ∀ᶠ y in 𝓝 x, u y - v y ≤ u x - v x := hm.isLocalMax (hv.2.1.mem_nhds hx)
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.eventually_iff.mp
    ((hv.2.1.eventually_mem hx).and hmax)
  have hBV : closedBall x r ⊆ V := fun _ hy => (hball hy).1
  obtain ⟨C, hC, hcomp⟩ := habp x r hr (hBV.trans hVU)
  obtain ⟨c, hc, hcε⟩ := exists_pos_mul_lt hε (L * (2 * (n : ℝ)))
  have hq := sobolev_test_add_centered_quadratic hv x c
  have hnonpos : ∀ᵐ y ∂volume.restrict (ball x r), F (H y + (2 * c) • (1 : Sym n)) ≤ 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_closedBall.trans hBV) hb]
      with y hy
    linarith only [hy, hcε, elliptic_add_identity_le hF (H y) (show 0 ≤ 2 * c by positivity)]
  obtain ⟨δ, hδ, hgap⟩ := exists_pos_mul_lt (mul_pos hc (sq_pos_of_pos hr)) (C + 2)
  obtain ⟨w, W, hw, hW, hWH, hclose, herr⟩ := exists_smooth_operator_approximation
    hp hF hl hL hq (isCompact_closedBall x r) hBV hδ
  have hpos := ENNReal.toReal_lt_of_lt_ofReal
    ((eLpNorm_posPart_le_of_nonpos hF.1 hW ball_subset_closedBall hnonpos _).trans_lt herr)
  have hboundary : ∀ y ∈ sphere x r, u y - w y ≤ u x - v x - c * r ^ 2 + δ := by
    intro y hy
    have hyB := sphere_subset_closedBall hy
    have hyw := (abs_lt.mp (hclose y hyB)).1
    rw [← dist_eq_norm, mem_sphere.mp hy] at hyw
    linarith only [hyw, (hball hyB).2]
  have hcenter := (abs_lt.mp (hclose x (mem_closedBall_self hr.le))).2
  simp only [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero] at hcenter
  linarith only [hcenter, hgap, hcomp w W hw hW hWH _ hboundary,
    mul_le_mul_of_nonneg_left hpos.le hC]

end EndpointFN.Foundation

end
