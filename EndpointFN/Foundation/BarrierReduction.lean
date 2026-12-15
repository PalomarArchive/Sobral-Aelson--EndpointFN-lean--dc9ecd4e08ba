module

public import EndpointFN.Foundation.LpSubsolution
public import EndpointFN.Frozen.InFamily
import EndpointFN.Foundation.LpDifference
import EndpointFN.Foundation.BoundaryBarriers
import EndpointFN.Foundation.ABPNorm
import EndpointFN.Foundation.PucciFamily

/-! # From strong majorants to the Lᵖ viscosity maximum estimate

The input is a single one-sided barrier for each nonnegative source. Its
size is measured at exponent n while the test exponent stays p. Equality
of the strong source, prescribed trace and uniqueness are unnecessary.
-/

public section

open Set Filter Metric MeasureTheory
open scoped ENNReal

namespace EndpointFN.Foundation

variable {n : ℕ} {l L p K : ℝ}

/-- Strong majorants imply the required ABP inequality with the same constant. -/
theorem lp_abp_of_barriers (hn : 2 ≤ n) (hl : 0 < l) (hlL : l ≤ L)
    (hbar : ∀ b : Point n → ℝ, MemLp b (ENNReal.ofReal p) (volume.restrict (ball 0 1)) →
      (∀ᵐ x ∂volume.restrict (ball 0 1), 0 ≤ b x) →
      ∃ (v : Point n → ℝ) (H : Point n → Sym n), sobolev_test p (ball 0 1) v H ∧
        ContinuousOn v (closedBall 0 1) ∧ (∀ x ∈ sphere 0 1, 0 ≤ v x) ∧
        (∀ᵐ x ∂volume.restrict (ball 0 1), pucci L l (H x) ≤ -b x) ∧
        ∀ x ∈ ball 0 1, v x ≤ K * (eLpNorm b n (volume.restrict (ball 0 1))).toReal)
    (b u : Point n → ℝ) (hb : MemLp b (ENNReal.ofReal p) (volume.restrict (ball 0 1)))
    (hb' : ∀ᵐ x ∂volume.restrict (ball 0 1), 0 ≤ b x)
    (hc : ContinuousOn u (closedBall 0 1))
    (hu : lp_subsolution p (pucci L l) (ball 0 1) u (fun x => -b x))
    (hbd : ∀ x ∈ frontier (ball 0 1), u x ≤ 0) :
    ∀ x ∈ ball 0 1, u x ≤ K * (eLpNorm b n (volume.restrict (ball 0 1))).toReal := by
  obtain ⟨v,H,hv,hvc,hvb,hh,hs⟩ := hbar b hb hb'
  have hp := in_family_pucci_max (n := n) hl hlL
  have ht := ordinary_subsolution_sub_barrier hp.1 hu Subset.rfl hv hh
  have hcl := closure_ball (0 : Point n) one_ne_zero
  have hk : IsCompact (closure (ball (0 : Point n) 1)) := hcl.symm ▸ isCompact_closedBall _ _
  have hcc : ContinuousOn (u-v) (closure (ball 0 1)) := by
    rw [hcl]
    exact hc.sub hvc
  have hzero : ∀ z : Point n, has_hessian (fun _ => (0 : ℝ)) z 0 := by
    intro z
    simpa using has_hessian_affine (0 : Point n →L[ℝ] ℝ) 0 z
  have hle := ordinary_subsolution_le_smooth (v := fun _ => 0)
    (by omega) hl hp.1 hk ht hcc continuousOn_const contDiffOn_const
    (fun z _ => ⟨0, hzero z, hp.2.le⟩) (by
      intro z hz
      exact sub_nonpos.mpr ((hbd z hz).trans (hvb z (by rwa [frontier_ball _ one_ne_zero] at hz))))
  intro x hx
  exact (sub_nonpos.mp (hle x (subset_closure hx))).trans (hs x hx)

/-- Both signs give the n-norm bound before applying the volume embedding. -/
theorem bound_replacement_of_lp_abp (hn : 2 ≤ n) (hl : 0 < l) (hlL : l ≤ L)
    (hp : (n : ℝ) ≤ p) (hK : 0 < K)
    (habp : ∀ b u : Point n → ℝ,
      MemLp b (ENNReal.ofReal p) (volume.restrict (ball 0 1)) →
      (∀ᵐ x ∂volume.restrict (ball 0 1), 0 ≤ b x) →
      ContinuousOn u (closedBall 0 1) →
      lp_subsolution p (pucci L l) (ball 0 1) u (fun x => -b x) →
      (∀ x ∈ frontier (ball 0 1), u x ≤ 0) →
      ∀ x ∈ ball 0 1, u x ≤ K * (eLpNorm b n (volume.restrict (ball 0 1))).toReal)
    {G : Sym n → ℝ} (hG : in_family l L G) {g w h : Point n → ℝ}
    (hg : MemLp g (ENNReal.ofReal p) (volume.restrict (ball 0 1)))
    (hwc : ContinuousOn w (closedBall 0 1)) (hhc : ContinuousOn h (closedBall 0 1))
    (hw : lp_solution p G (ball 0 1) w g) (hh : homogeneous_solution G (ball 0 1) h)
    (he : EqOn w h (frontier (ball 0 1))) :
    eLpNorm (w-h) ⊤ (volume.restrict (ball 0 1)) ≤
      ENNReal.ofReal K * eLpNorm g n (volume.restrict (ball 0 1)) := by
  obtain ⟨hp',hm'⟩ := lp_pucci_replacement_difference (by omega) hl hlL hG hw hh
  obtain ⟨hg',hgn⟩ := memLp_abs_and_eLpNorm_eq_unitBall hg
  have ha := habp _ _ hg' (Eventually.of_forall fun x => abs_nonneg (g x))
    (hwc.sub hhc) hp' (fun x hx => sub_nonpos.mpr (he hx).le)
  have hb := habp _ _ hg' (Eventually.of_forall fun x => abs_nonneg (g x))
    (hwc.sub hhc).neg hm' (fun x hx => by simp only [Pi.neg_apply, Pi.sub_apply, he hx,
      sub_self, neg_zero, le_refl])
  rw [hgn] at ha hb
  have hme := ((hwc.sub hhc).mono ball_subset_closedBall).aestronglyMeasurable (μ := volume) measurableSet_ball
  refine eLpNorm_sub_top_le_of_two_bounds hK.le
    (memLp_and_eLpNorm_le_unitBall hn hp hg).1 hme ha ?_
  intro x hx
  simpa only [Pi.neg_apply, Pi.sub_apply, neg_sub] using hb x hx

/-- The strong-barrier problem is the only remaining premise in this reduction.
At p=n the volume exponent vanishes. -/
theorem replacement_of_barriers (hn : 2 ≤ n) (hl : 0 < l) (hlL : l ≤ L)
    (hp : (n : ℝ) ≤ p) (hK : 0 < K)
    (hbar : ∀ b : Point n → ℝ, MemLp b (ENNReal.ofReal p) (volume.restrict (ball 0 1)) →
      (∀ᵐ x ∂volume.restrict (ball 0 1), 0 ≤ b x) →
      ∃ (v : Point n → ℝ) (H : Point n → Sym n), sobolev_test p (ball 0 1) v H ∧
        ContinuousOn v (closedBall 0 1) ∧ (∀ x ∈ sphere 0 1, 0 ≤ v x) ∧
        (∀ᵐ x ∂volume.restrict (ball 0 1), pucci L l (H x) ≤ -b x) ∧
        ∀ x ∈ ball 0 1, v x ≤ K * (eLpNorm b n (volume.restrict (ball 0 1))).toReal) :
    ∃ C : ℝ, 0 < C ∧
      ∀ G : Sym n → ℝ, in_family l L G →
      ∀ g w h : Point n → ℝ,
        MemLp g (ENNReal.ofReal p) (volume.restrict (ball 0 1)) →
        ContinuousOn w (closedBall 0 1) → ContinuousOn h (closedBall 0 1) →
        lp_solution p G (ball 0 1) w g → homogeneous_solution G (ball 0 1) h →
        EqOn w h (frontier (ball 0 1)) →
        eLpNorm (w - h) ⊤ (volume.restrict (ball 0 1)) ≤
          ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal p) (volume.restrict (ball 0 1)) := by
  have hvol : 0 < (volume (ball (0 : Point n) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  refine ⟨K * (volume (ball (0 : Point n) 1)).toReal ^ (1 / (n : ℝ) - 1 / p),
    mul_pos hK (Real.rpow_pos_of_pos hvol _), ?_⟩
  intro G hG g w h hg hw hh hsol hhom he
  refine (bound_replacement_of_lp_abp hn hl hlL hp hK
    (lp_abp_of_barriers hn hl hlL hbar) hG hg hw hh hsol hhom he).trans ?_
  rw [ENNReal.ofReal_mul hK.le, ← ENNReal.ofReal_rpow_of_pos hvol,
    ENNReal.ofReal_toReal measure_ball_lt_top.ne, mul_assoc]
  exact mul_le_mul_right (memLp_and_eLpNorm_le_unitBall hn hp hg).2 _

end EndpointFN.Foundation
end
