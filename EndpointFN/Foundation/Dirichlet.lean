module

public import EndpointFN.Frozen.InFamily
public import EndpointFN.Frozen.HomogeneousSolution
import EndpointFN.Foundation.Perron
import EndpointFN.Foundation.PerronContinuity
import EndpointFN.Foundation.BoundaryBarriers

/-! # Existence for the homogeneous Dirichlet problem on the unit ball

The construction uses only the continuous data on the sphere. Affine support
functions give both boundary control and the bounds on the upper envelope.
-/

public section

open Set Filter Metric
open scoped Topology

namespace EndpointFN.Foundation

variable {n : ℕ} {l L : ℝ} {F : Sym n → ℝ} {φ : Point n → ℝ}

private theorem sphere_perron_bounds (hn : 0 < n) (hl : 0 < l) (hF : in_family l L F)
    (hp : ContinuousOn φ (frontier (ball 0 1))) :
    (perronClass F (ball 0 1) φ).Nonempty ∧
    ∀ x ∈ closure (ball 0 1), BddAbove (Set.image (fun w => w x)
      (perronClass F (ball 0 1) φ)) := by
  have hk : IsCompact (closure (ball (0 : Point n) 1)) := by
    rw [closure_ball _ one_ne_zero]
    exact isCompact_closedBall _ _
  have hfr := hk.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨M, _, hM⟩ := (hfr.image_of_continuousOn hp).isBounded.exists_pos_norm_le
  have hb (y : Point n) (hy : y ∈ frontier (ball 0 1)) : -M ≤ φ y ∧ φ y ≤ M :=
    abs_le.mp (by simpa using hM _ (mem_image_of_mem φ hy))
  refine ⟨⟨_, affine_mem_perronClass hl.le hF isOpen_ball 0 (-M) ?_⟩, ?_⟩
  · intro y hy
    simpa using (hb y hy).1
  · intro x hx
    refine ⟨M, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    simpa using perron_member_le_affine hn hl hF hk hw 0 M
      (fun z hz => by simpa using (hb z hz).2) x hx

private theorem sphere_perron_pair (hn : 0 < n) (hl : 0 < l) (hF : in_family l L F)
    (hp : ContinuousOn φ (frontier (ball 0 1)))
    (z : Point n) (hz : z ∈ frontier (ball 0 1)) (ε : ℝ) (hε : 0 < ε) :
    ∃ v ∈ perronClass F (ball 0 1) φ, ∃ B : Point n → ℝ,
      Continuous B ∧ v z = φ z - ε ∧ B z = φ z + ε ∧
      ∀ u ∈ perronClass F (ball 0 1) φ, ∀ y ∈ closure (ball 0 1), u y ≤ B y := by
  have hk : IsCompact (closure (ball (0 : Point n) 1)) := by
    rw [closure_ball _ one_ne_zero]
    exact isCompact_closedBall _ _
  rw [frontier_ball _ one_ne_zero] at hp hz
  obtain ⟨A, b, he, h⟩ := exists_sphere_barrier hp hz hε
  have hdata (x : Point n) (hx : x ∈ frontier (ball 0 1)) :
      φ z - b + (-A) x ≤ φ x ∧ φ x ≤ φ z + b + A x := by
    rw [frontier_ball _ one_ne_zero] at hx
    obtain ⟨h₁, h₂⟩ := abs_le.mp (h x hx)
    rw [neg_apply]
    constructor <;> linarith only [h₁, h₂]
  refine ⟨_, affine_mem_perronClass hl.le hF isOpen_ball (-A) (φ z - b)
    (fun x hx => (hdata x hx).1), fun y => φ z + b + A y,
    continuous_const.add A.continuous, ?_, ?_, fun u hu =>
      perron_member_le_affine hn hl hF hk hu A (φ z + b) (fun x hx => (hdata x hx).2)⟩
  · rw [neg_apply]
    linarith only [he]
  · linarith only [he]

/-- Dirichlet existence for Lemma 3.1. No uniqueness hypothesis is required. -/
theorem exists_homogeneous_dirichlet (hn : 0 < n) (hl : 0 < l) (hF : in_family l L F)
    (hp : ContinuousOn φ (frontier (ball 0 1))) :
    ∃ h : Point n → ℝ, ContinuousOn h (closedBall 0 1) ∧
      homogeneous_solution F (ball 0 1) h ∧ EqOn h φ (frontier (ball 0 1)) := by
  obtain ⟨hne, hbd⟩ := sphere_perron_bounds hn hl hF hp
  have hk : IsCompact (frontier (ball (0 : Point n) 1)) := by
    rw [frontier_ball _ one_ne_zero]
    exact isCompact_sphere _ _
  have hc : ContinuousOn (perronEnvelope F (ball 0 1) φ) (closure (ball 0 1)) := by
    apply UniformContinuousOn.continuousOn
    apply uniformContinuousOn_perronEnvelope hk hne hbd
    intro z hz r hr
    obtain ⟨v, hv, B, hB, hvz, hBz, h⟩ := sphere_perron_pair hn hl hF hp z hz _ (half_pos hr)
    exact ⟨v, hv, B, hB, by rw [hBz, hvz]; linarith, h⟩
  refine ⟨_, by simpa only [closure_ball _ one_ne_zero] using hc,
    homogeneous_solution_perron hF.1 hl.le hne (fun x hx => hbd x (subset_closure hx)) hc,
    ?_⟩
  intro z hz
  refine le_antisymm (perronEnvelope_le hne (fun u hu => hu.2.2 z hz)) ?_
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨v, hv, _, _, hvz, _⟩ := sphere_perron_pair hn hl hF hp z hz ε hε
  rw [← sub_le_iff_le_add, ← hvz]
  exact le_perronEnvelope hv (hbd z (frontier_subset_closure hz))

end EndpointFN.Foundation
end
