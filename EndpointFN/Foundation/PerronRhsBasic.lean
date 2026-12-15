module

public import EndpointFN.Foundation.PerronBasic
import EndpointFN.Foundation.ClassicalContact

/-! # Ordinary viscosity tests for a variable right-hand side

The operator is increasing. At upper contacts the operator value is at least
the source value, and at lower contacts the inequality is reversed.
-/

@[expose] public section

open Set

namespace EndpointFN.Foundation

/-- The upper-contact half of the ordinary equation with right-hand side g. -/
def ordinary_subsolution_rhs {n : ℕ} (G : Sym n → ℝ) (U : Set (Point n))
    (u g : Point n → ℝ) : Prop :=
  IsOpen U ∧ ContinuousOn u U ∧
  ∀ x ∈ U, ∀ v : Point n → ℝ, ContDiffAt ℝ 2 v x →
    ∀ H : Sym n, has_hessian v x H → IsLocalMaxOn (u - v) U x → g x ≤ G H

/-- The lower-contact half of the ordinary equation with right-hand side g. -/
def ordinary_supersolution_rhs {n : ℕ} (G : Sym n → ℝ) (U : Set (Point n))
    (u g : Point n → ℝ) : Prop :=
  IsOpen U ∧ ContinuousOn u U ∧
  ∀ x ∈ U, ∀ v : Point n → ℝ, ContDiffAt ℝ 2 v x →
    ∀ H : Sym n, has_hessian v x H → IsLocalMinOn (u - v) U x → G H ≤ g x

variable {n : ℕ} {l L : ℝ} {G : Sym n → ℝ} {U V : Set (Point n)} {u g : Point n → ℝ}

theorem restrict_ordinary_subsolution_rhs (hu : ordinary_subsolution_rhs G U u g)
    (hV : IsOpen V) (h : V ⊆ U) : ordinary_subsolution_rhs G V u g := by
  refine ⟨hV, hu.2.1.mono h, ?_⟩
  intro y hy v hv H hH hm
  exact hu.2.2 y (h hy) v hv H hH ((hm.isLocalMax (hV.mem_nhds hy)).isLocalMaxOn U)

/-- Freezing a lower bound on the source reduces upper tests to a constant shift
of the operator. Normalization of the shifted operator is unnecessary. -/
theorem ordinary_subsolution_shift_of_rhs (hu : ordinary_subsolution_rhs G U u g)
    {m : ℝ} (hm : ∀ x ∈ U, m ≤ g x) :
    ordinary_subsolution (fun H => G H - m) U u :=
  ⟨hu.1, hu.2.1, fun x hx v hv H hH hmax =>
    sub_nonneg.mpr ((hm x hx).trans (hu.2.2 x hx v hv H hH hmax))⟩

theorem ordinary_subsolution_rhs_of_has_hessian (hG : elliptic l L G) (hl : 0 ≤ l)
    (hU : IsOpen U) (hu : ∀ x ∈ U, ∃ H : Sym n, has_hessian u x H ∧ g x ≤ G H) :
    ordinary_subsolution_rhs G U u g := by
  refine ⟨hU, ?_, ?_⟩
  · intro y hy
    obtain ⟨_, hH, _⟩ := hu y hy
    exact hH.1.self_of_nhds.continuousAt.continuousWithinAt
  intro y hy v _ K hK hm
  obtain ⟨_, hH, hle⟩ := hu y hy
  exact hle.trans ((elliptic_contact hG hl hH hK).1 (hm.isLocalMax (hU.mem_nhds hy)))

end EndpointFN.Foundation

end
