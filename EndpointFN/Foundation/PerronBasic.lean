module

public import EndpointFN.Frozen.HomogeneousSolution
public import EndpointFN.Frozen.Elliptic
public import Mathlib.Topology.Piecewise
import EndpointFN.Foundation.ClassicalContact

/-! # Upper tests and Perron's class

The sign and test functions in the subsolution condition are exactly the upper-contact
clause of `homogeneous_solution`. A member of the class is continuous on the closure
and lies below the prescribed datum on the frontier. Pasting takes a maximum on
an open overlap and retains the old function at the seam.
-/

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology Classical

namespace EndpointFN.Foundation

variable {n : ℕ} {l L : ℝ} {G : Sym n → ℝ} {S U V : Set (Point n)}
  {u v w φ : Point n → ℝ} {x : Point n}

/-- The upper-test half of the ordinary homogeneous viscosity equation. -/
def ordinary_subsolution {n : ℕ} (G : Sym n → ℝ) (U : Set (Point n)) (u : Point n → ℝ) : Prop :=
  IsOpen U ∧ ContinuousOn u U ∧
  ∀ x ∈ U, ∀ v : Point n → ℝ, ContDiffAt ℝ 2 v x →
    ∀ H : Sym n, has_hessian v x H → IsLocalMaxOn (u - v) U x → 0 ≤ G H

/-- Continuous subsolutions with boundary values bounded above by the datum. -/
def perronClass {n : ℕ} (G : Sym n → ℝ) (U : Set (Point n)) (φ : Point n → ℝ) :
    Set (Point n → ℝ) :=
  {u | ordinary_subsolution G U u ∧ ContinuousOn u (closure U) ∧
    ∀ x ∈ frontier U, u x ≤ φ x}

/-- The pointwise supremum of the Perron class. Order properties below require
the corresponding nonemptiness or boundedness hypotheses. -/
def perronEnvelope {n : ℕ} (G : Sym n → ℝ) (U : Set (Point n)) (φ : Point n → ℝ)
    (x : Point n) : ℝ :=
  sSup (Set.image (fun u => u x) (perronClass G U φ))

theorem le_perronEnvelope (hu : u ∈ perronClass G U φ)
    (hbd : BddAbove (Set.image (fun w => w x) (perronClass G U φ))) :
    u x ≤ perronEnvelope G U φ x :=
  le_csSup hbd ⟨u, hu, rfl⟩

theorem perronEnvelope_le (hne : (perronClass G U φ).Nonempty) {a : ℝ}
    (h : ∀ u ∈ perronClass G U φ, u x ≤ a) : perronEnvelope G U φ x ≤ a := by
  apply csSup_le (hne.image (fun u => u x))
  rintro _ ⟨u, hu, rfl⟩
  exact h u hu

/-- Classical Hessian inequalities suffice for all upper contacts. -/
theorem ordinary_subsolution_of_has_hessian (hG : elliptic l L G) (hl : 0 ≤ l) (hU : IsOpen U)
    (hu : ∀ x ∈ U, ∃ H : Sym n, has_hessian u x H ∧ 0 ≤ G H) :
    ordinary_subsolution G U u := by
  refine ⟨hU, ?_, ?_⟩
  · intro y hy
    obtain ⟨_, hH, _⟩ := hu y hy
    exact hH.1.self_of_nhds.continuousAt.continuousWithinAt
  intro y hy v _ K hK hm
  obtain ⟨_, hH, hle⟩ := hu y hy
  exact hle.trans ((elliptic_contact hG hl hH hK).1 (hm.isLocalMax (hU.mem_nhds hy)))

theorem restrict_ordinary_subsolution (hu : ordinary_subsolution G U u)
    (hV : IsOpen V) (h : V ⊆ U) : ordinary_subsolution G V u := by
  refine ⟨hV, hu.2.1.mono h, ?_⟩
  intro y hy v hv H hH hm
  exact hu.2.2 y (h hy) v hv H hH ((hm.isLocalMax (hV.mem_nhds hy)).isLocalMaxOn U)

/-- Upper tests transfer to any subsolution touching a function from below on a neighborhood. -/
theorem ordinary_subsolution_of_support (hU : IsOpen U) (hw : ContinuousOn w U)
    (hs : ∀ x ∈ U, ∃ V : Set (Point n), x ∈ V ∧ V ⊆ U ∧
      ∃ u, ordinary_subsolution G V u ∧ u x = w x ∧ ∀ y ∈ V, u y ≤ w y) :
    ordinary_subsolution G U w := by
  refine ⟨hU, hw, ?_⟩
  intro x hx v hv H hH hm
  obtain ⟨V, hxV, hVU, u, hu, he, hle⟩ := hs x hx
  apply hu.2.2 x hxV v hv H hH
  filter_upwards [self_mem_nhdsWithin, hm.mono hVU] with y hy hmax
  change u y - v y ≤ u x - v x
  rw [he]
  exact (sub_le_sub (hle y hy) (le_refl (v y))).trans hmax

theorem ordinary_subsolution_max (hu : ordinary_subsolution G U u)
    (hv : ordinary_subsolution G U v) :
    ordinary_subsolution G U (fun y => max (u y) (v y)) := by
  apply ordinary_subsolution_of_support hu.1 (hu.2.1.sup hv.2.1)
  intro y hy
  rcases le_total (u y) (v y) with h | h
  · exact ⟨U, hy, Subset.rfl, v, hv, (max_eq_right h).symm, fun _ _ => le_max_right _ _⟩
  · exact ⟨U, hy, Subset.rfl, u, hu, (max_eq_left h).symm, fun _ _ => le_max_left _ _⟩

/-- Continuity across a seam where taking a maximum leaves the old values unchanged. -/
theorem continuousOn_patch_max (hu : ContinuousOn u S) (hv : ContinuousOn v (S ∩ closure V))
    (hb : ∀ x ∈ S ∩ frontier V, v x ≤ u x) :
    ContinuousOn (V.piecewise (fun y => max (u y) (v y)) u) S :=
  ContinuousOn.piecewise (fun y hy => max_eq_left (hb y hy))
    ((hu.mono inter_subset_left).sup hv) (hu.mono inter_subset_left)

/-- Paste a subsolution into an overlap by a maximum, with the original values outside.
At a seam point the original subsolution remains a lower support. -/
theorem ordinary_subsolution_patch (hu : ordinary_subsolution G U u)
    (hv : ordinary_subsolution G (U ∩ V) v) (hvc : ContinuousOn v (U ∩ closure V))
    (hb : ∀ x ∈ U ∩ frontier V, v x ≤ u x) :
    ordinary_subsolution G U (V.piecewise (fun y => max (u y) (v y)) u) := by
  apply ordinary_subsolution_of_support hu.1 (continuousOn_patch_max hu.2.1 hvc hb)
  intro y hy
  by_cases hyV : y ∈ V
  · have hm := ordinary_subsolution_max (restrict_ordinary_subsolution hu hv.1 inter_subset_left) hv
    refine ⟨U ∩ V, ⟨hy, hyV⟩, inter_subset_left, _, hm, ?_, fun z hz => ?_⟩
    · rw [Set.piecewise_eq_of_mem V _ _ hyV]
    · rw [Set.piecewise_eq_of_mem V _ _ hz.2]
  · refine ⟨U, hy, Subset.rfl, u, hu, ?_, fun z _ => ?_⟩
    · rw [Set.piecewise_eq_of_notMem V _ _ hyV]
    by_cases hz : z ∈ V
    · rw [Set.piecewise_eq_of_mem V _ _ hz]
      exact le_max_left _ _
    · rw [Set.piecewise_eq_of_notMem V _ _ hz]

end EndpointFN.Foundation

end
end
