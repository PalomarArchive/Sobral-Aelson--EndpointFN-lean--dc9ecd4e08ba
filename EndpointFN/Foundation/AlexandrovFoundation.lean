module
/-
Copyright (c) 2026 Behrooz Moosavi. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Behrooz Moosavi

Adapted for EndpointFN from the Alexandrov proof in Plaplacian v1.3.
Imports are localized and images use Set.image. See NOTICE.md.
-/
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Matrix.Spectrum

/-! Euclidean and algebraic preliminaries for Alexandrov's theorem. See NOTICE.md. -/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Topology Filter MeasureTheory Metric
namespace PLaplacian

-- Adapted from the upstream module Plaplacian.Average.
abbrev EuclSpace (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

-- Adapted from the upstream module Plaplacian.Jets.
abbrev Bilin (d : ℕ) := EuclSpace d →L[ℝ] EuclSpace d →L[ℝ] ℝ

-- Adapted from the upstream module Plaplacian.Jets.
def SuperJet (u : EuclSpace d → ℝ) (x : EuclSpace d) :
    Set (EuclSpace d × Bilin d) :=
  {qX | ∀ η > 0, ∀ᶠ y in 𝓝 x,
    u y ≤ u x + inner ℝ qX.1 (y - x)
      + (1 / 2) * (qX.2 (y - x)) (y - x) + η * ‖y - x‖ ^ 2}

/-- **The second-order subjet.** -/
def SubJet (u : EuclSpace d → ℝ) (x : EuclSpace d) :
    Set (EuclSpace d × Bilin d) :=
  {qX | ∀ η > 0, ∀ᶠ y in 𝓝 x,
    u x + inner ℝ qX.1 (y - x)
      + (1 / 2) * (qX.2 (y - x)) (y - x) - η * ‖y - x‖ ^ 2 ≤ u y}

-- Adapted from the upstream module Plaplacian.IshiiFoundations.
def TwiceDiffAt (f : EuclSpace d → ℝ) (x q : EuclSpace d) (X : Bilin d) : Prop :=
  (q, X) ∈ SuperJet f x ∧ (q, X) ∈ SubJet f x

-- Adapted from the upstream module Plaplacian.IshiiFoundations.
def AlexandrovThm (d : ℕ) : Prop :=
  ∀ f : EuclSpace d → ℝ, ConvexOn ℝ univ f →
    ∀ᵐ x ∂(volume : Measure (EuclSpace d)), ∃ q X, TwiceDiffAt f x q X

-- Adapted from the upstream module Plaplacian.FormCompact.
abbrev obasis (d : ℕ) : OrthonormalBasis (Fin d) ℝ (EuclSpace d) :=
  EuclideanSpace.basisFun (Fin d) ℝ

/-- The coordinate functional. -/
def coordF (i : Fin d) : EuclSpace d →L[ℝ] ℝ :=
  InnerProductSpace.toDual ℝ (EuclSpace d) (obasis d i)

theorem coordF_apply (i : Fin d) (u : EuclSpace d) :
    coordF i u = inner ℝ (obasis d i) u := by
  simp [coordF]

/-- **The form of a matrix.** -/
def formOfMatrix (A : Fin d → Fin d → ℝ) : Bilin d :=
  ∑ i, ∑ j, A i j • (coordF i).smulRight (coordF j)

-- Sums and scalar multiples of forms, applied twice.
theorem formOfMatrix_apply (A : Fin d → Fin d → ℝ) (u w : EuclSpace d) :
    (formOfMatrix A u) w
      = ∑ i, ∑ j, A i j * (inner ℝ (obasis d i) u * inner ℝ (obasis d j) w) := by
  simp only [formOfMatrix, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    coordF_apply, smul_eq_mul]


-- Adapted from the upstream module Plaplacian.PenaltyP.
theorem norm_sq_convex_comb {a b : ℝ} (hab : a + b = 1) (x y : EuclSpace d) :
    ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
    real_inner_smul_left, real_inner_smul_right, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  have hb : b = 1 - a := by linarith
  subst hb
  ring

end PLaplacian
end
