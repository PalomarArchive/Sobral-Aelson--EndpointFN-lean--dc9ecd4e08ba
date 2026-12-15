module

public import EndpointFN.Foundation.PerronRhsBasic
public import EndpointFN.Frozen.InFamily
import EndpointFN.Foundation.PerronRhs
import EndpointFN.Foundation.PerronRhsContinuity
import EndpointFN.Foundation.PerronRhsBarriers
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.Linarith

/-! # Ordinary Dirichlet existence for a continuous source on a ball

The Perron envelope has both contact inequalities with the given right-hand
side g. In the convention F(D²h) = −b one takes g = −b.
-/

public section

open Set Metric

namespace EndpointFN.Foundation

variable {n : ℕ} {l L R : ℝ} {F : Sym n → ℝ} {x : Point n} {φ g : Point n → ℝ}

/-- The data need only be continuous on the indicated closed ball and frontier. -/
theorem exists_ordinary_dirichlet_rhs (hn : 0 < n) (hl : 0 < l) (hF : in_family l L F)
    (hR : 0 < R) (hg : ContinuousOn g (closedBall x R))
    (hp : ContinuousOn φ (frontier (ball x R))) :
    ∃ h : Point n → ℝ, ContinuousOn h (closedBall x R) ∧
      ordinary_subsolution_rhs F (ball x R) h g ∧
      ordinary_supersolution_rhs F (ball x R) h g ∧
      EqOn h φ (frontier (ball x R)) ∧
      ∃ M : ℝ, 0 < M ∧ ∀ y ∈ closedBall x R, |h y| ≤ M := by
  let : NeZero n := ⟨hn.ne'⟩
  have hfr : (frontier (ball x R)).Nonempty := by
    rw [frontier_ball _ hR.ne']
    exact NormedSpace.sphere_nonempty.mpr hR.le
  obtain ⟨z, hz⟩ := hfr
  obtain ⟨v, hv, B, _, _, _, hmaj⟩ := sphere_perron_rhs_pair hn hl hF hR hg hp hz one_pos
  have hne : (perronClassRhs F (ball x R) φ g).Nonempty := ⟨v, hv⟩
  have hbd (y) (hy : y ∈ closure (ball x R)) :
      BddAbove (Set.image (fun w => w y) (perronClassRhs F (ball x R) φ g)) := by
    refine ⟨B y, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact hmaj u hu y hy
  have hk : IsCompact (closure (ball x R)) := by
    rw [closure_ball _ hR.ne']
    exact isCompact_closedBall _ _
  have hgc : ContinuousOn g (closure (ball x R)) := by rwa [closure_ball _ hR.ne']
  have hc : ContinuousOn (perronEnvelopeRhs F (ball x R) φ g) (closure (ball x R)) := by
    apply UniformContinuousOn.continuousOn
    apply uniformContinuousOn_perronEnvelopeRhs hn hl hF.1 hk hgc hne hbd
    intro w hw r hr
    obtain ⟨u, hu, A, hA, he, he', h⟩ := sphere_perron_rhs_pair hn hl hF hR hg hp hw (half_pos hr)
    exact ⟨u, hu, A, hA, by rw [he, he']; linarith, h⟩
  obtain ⟨hsub, hsuper⟩ := ordinary_perron_rhs hF.1 hl.le (hg.mono ball_subset_closedBall)
    hne (fun y hy => hbd y (subset_closure hy)) hc
  rw [closure_ball _ hR.ne'] at hc
  refine ⟨_, hc, hsub, hsuper, ?_, ?_⟩
  · intro w hw
    refine le_antisymm (perronEnvelopeRhs_le hne (fun u hu => hu.2.2 w hw)) ?_
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨u, hu, _, _, he, _⟩ := sphere_perron_rhs_pair hn hl hF hR hg hp hw hε
    rw [← sub_le_iff_le_add, ← he]
    exact le_perronEnvelopeRhs hu (hbd w (frontier_subset_closure hw))
  · obtain ⟨M, hM, hb⟩ := ((isCompact_closedBall x R).image_of_continuousOn hc).isBounded.exists_pos_norm_le
    exact ⟨M, hM, fun y hy => by simpa only [Real.norm_eq_abs] using hb _ (mem_image_of_mem _ hy)⟩

end EndpointFN.Foundation

end
