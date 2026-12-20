module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Order.LocalExtr
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.EMetricSpace.Diam
import EndpointFN

/-!
# Endpoint differentiability moduli for fully nonlinear elliptic equations

Aelson Sobral and Eduardo V. Teixeira, arXiv:2609.16326v1, §§2–7.
The two endpoint estimates control affine errors for solutions of F(D²u) = f.
One pair of homogeneous decay parameters works throughout `endpoint_family`.
No optimality of the exponent is assumed or asserted.

The finite real exponents and the two notions of viscosity solution below are explicit.
In §7 the general multiplier is nonnegative. For the scalar profile at p(1 − α) = n, local
integrability of its p-th power requires p(m − 1) < −1. This criterion is separate
from the assertions about actual sources.
See `docs/ERRATA-AND-DEVIATIONS.md` for the correspondence with the paper.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff
namespace EndpointFN.Palomar

/-! ## Spaces and operators -/

/-- §§1–2. Euclidean space with its usual inner product and Lebesgue volume. -/
@[reducible] def Point (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Self-adjoint real matrices are exactly symmetric matrices. -/
@[reducible] def Sym (n : ℕ) := ↥(selfAdjoint (Matrix (Fin n) (Fin n) ℝ))

/-- The weights multiply the sum of positive eigenvalues and the signed sum of negative
eigenvalues, respectively. -/
def pucci {n : ℕ} (pos neg : ℝ) (X : Sym n) : ℝ :=
  let e := Matrix.IsHermitian.eigenvalues (show X.val.IsHermitian from X.property)
  pos * (∑ i, max (e i) 0) + neg * (∑ i, min (e i) 0)

/-- Definition 2.1. The operator is continuous and its increments lie between the lower and
upper Pucci operators with parameters l, L. -/
def elliptic {n : ℕ} (l L : ℝ) (G : Sym n → ℝ) : Prop :=
  Continuous G ∧ ∀ X Y : Sym n,
    pucci l L (X - Y) ≤ G X - G Y ∧ G X - G Y ≤ pucci L l (X - Y)

/-- §2. Continuous uniformly elliptic operators normalized by G(0) = 0. -/
def in_family {n : ℕ} (l L : ℝ) (G : Sym n → ℝ) : Prop :=
  elliptic l L G ∧ G 0 = 0

/-! ## Affine approximation and interior regularity -/

/-- The infimum of the essential sup norm of u minus an affine function on U, for Lebesgue
measure restricted to U. -/
def excess {n : ℕ} (U : Set (Point n)) (u : Point n → ℝ) : ℝ≥0∞ :=
  ⨅ (a : ℝ) (b : Point n),
    eLpNorm (fun x => u x - (a + ⟪b, x⟫)) ⊤ (volume.restrict U)

/-- The logarithmic weight 1 + log(R/r) for radii 0 < r ≤ R. -/
def logWeight {R : ℝ} (r : Ioc (0 : ℝ) R) : ℝ :=
  1 + Real.log (R / r.val)

/-- K has compact closure contained in U. The set K need not be closed. -/
def inside {n : ℕ} (K U : Set (Point n)) : Prop :=
  IsCompact (closure K) ∧ closure K ⊆ U

/-- Theorem 2.2. Differentiability throughout U with an α-Hölder gradient on each relatively
compact subset, here with exponent a. -/
def c1_holder_loc {n : ℕ} (U : Set (Point n)) (u : Point n → ℝ) (a : ℝ) : Prop :=
  (∀ x ∈ U, DifferentiableAt ℝ u x) ∧
  ∀ K : Set (Point n), inside K U → ∃ M : ℝ, 0 ≤ M ∧
    ∀ x ∈ K, ∀ z ∈ K, ‖gradient u x - gradient u z‖ ≤ M * dist x z ^ a

/-- A quarter of the distance to the boundary, capped at one. An empty infimum gives infinity before capping. -/
def interiorRadius {n : ℕ} (K U : Set (Point n)) : ℝ :=
  (min 1 ((⨅ x ∈ K, infEDist x (frontier U)) / 4) : ℝ≥0∞).toReal

/-- Absolute error of the prescribed first-order expansion. -/
def affineError {n : ℕ} (u : Point n → ℝ) (y b x : Point n) : ℝ :=
  |u x - u y - ⟪b, x - y⟫|

/-! ## Classical and Sobolev tests -/

/-- Classical Hessian in the standard orthonormal coordinates, where twice differentiable. -/
def has_hessian {n : ℕ} (v : Point n → ℝ) (x : Point n) (H : Sym n) : Prop :=
  (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ v y) ∧ DifferentiableAt ℝ (fderiv ℝ v) x ∧
  ∀ i j : Fin n, H.val i j =
    fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Continuous viscosity solution on an open set. At upper C² contacts G evaluates to a
nonnegative number on the test Hessian, and at lower contacts to a nonpositive number. -/
def homogeneous_solution {n : ℕ} (G : Sym n → ℝ) (U : Set (Point n))
    (h : Point n → ℝ) : Prop :=
  IsOpen U ∧
  ContinuousOn h U ∧
  ∀ x ∈ U, ∀ v : Point n → ℝ, ContDiffAt ℝ 2 v x →
    ∀ H : Sym n, has_hessian v x H →
      (IsLocalMaxOn (h - v) U x → 0 ≤ G H) ∧
      (IsLocalMinOn (h - v) U x → G H ≤ 0)

/-- For positive finite p, Lᵖ membership on every compact subset of the open set U, using
restricted Lebesgue measure. -/
def local_lp {n : ℕ} (p : ℝ) (U : Set (Point n)) (v : Point n → ℝ) : Prop :=
  0 < p ∧ IsOpen U ∧
  ∀ K : Set (Point n), IsCompact K → K ⊆ U →
    MemLp v (ENNReal.ofReal p) (volume.restrict K)

/-- Distributional identity for the i-th partial derivative of locally integrable functions. -/
def weak_partial {n : ℕ} (U : Set (Point n)) (v w : Point n → ℝ) (i : Fin n) : Prop :=
  IsOpen U ∧
  LocallyIntegrableOn v U volume ∧ LocallyIntegrableOn w U volume ∧
  ∀ ψ : Point n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
    (∫ x in U, v x * fderiv ℝ ψ x (EuclideanSpace.single i 1)) =
      -(∫ x in U, w x * ψ x)

/-- A continuous representative with local Lᵖ weak derivatives through order two. H is the
symmetric weak Hessian. -/
def sobolev_test {n : ℕ} (p : ℝ) (U : Set (Point n))
    (v : Point n → ℝ) (H : Point n → Sym n) : Prop :=
  0 < p ∧ IsOpen U ∧
  ContinuousOn v U ∧ local_lp p U v ∧
  ∃ d : Fin n → Point n → ℝ, ∀ i,
    local_lp p U (d i) ∧ weak_partial U v (d i) i ∧
    ∀ j, local_lp p U (fun x => (H x).val i j) ∧
      weak_partial U (d i) (fun x => (H x).val i j) j

/-- A continuous solution on U tested on every open subset. A strict a.e. upper bound F(H) ≤ f −
ε excludes local maxima of u − v. The reverse inequality with f + ε excludes local minima. -/
def lp_solution {n : ℕ} (p : ℝ) (F : Sym n → ℝ) (U : Set (Point n))
    (u f : Point n → ℝ) : Prop :=
  0 < p ∧ IsOpen U ∧
  ContinuousOn u U ∧
  ∀ V : Set (Point n), IsOpen V → V ⊆ U →
    ∀ (v : Point n → ℝ) (H : Point n → Sym n), sobolev_test p V v H →
    ∀ ε : ℝ, 0 < ε →
      ((∀ᵐ x ∂volume.restrict V, F (H x) ≤ f x - ε) →
        ∀ y ∈ V, ¬ IsLocalMaxOn (u - v) V y) ∧
      ((∀ᵐ x ∂volume.restrict V, f x + ε ≤ F (H x)) →
        ∀ y ∈ V, ¬ IsLocalMinOn (u - v) V y)

/-- Proposition 7.1. On the open set U, v has a classical Hessian at each point and g equals F
applied to that Hessian. -/
def classical_source {n : ℕ} (F : Sym n → ℝ) (U : Set (Point n))
    (v g : Point n → ℝ) : Prop :=
  IsOpen U ∧
  ∀ x ∈ U, ∃ H : Sym n, has_hessian v x H ∧ g x = F H

/-- On each compact subset of U the function is a.e. strongly measurable and tᵖ times the
measure of its strict superlevel set in absolute value is bounded over t > 0. -/
def local_weak_lp {n : ℕ} (p : ℝ) (U : Set (Point n)) (g : Point n → ℝ) : Prop :=
  0 < p ∧ IsOpen U ∧
  ∀ K : Set (Point n), IsCompact K → K ⊆ U →
    AEStronglyMeasurable g (volume.restrict K) ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 < t →
      ENNReal.ofReal (t ^ p) * volume {x ∈ K | t < |g x|} ≤ ENNReal.ofReal M

/-! ## Moduli and recurrences -/

/-- Definition 4.3. On [0,D] the modulus is continuous, nondecreasing, zero at the origin and
positive elsewhere. Infinite D gives the full nonnegative half-line. -/
def is_modulus (D : ℝ≥0∞) (w : ℝ → ℝ) : Prop :=
  let I := {r : ℝ | 0 ≤ r ∧ ENNReal.ofReal r ≤ D}
  ContinuousOn w I ∧ MonotoneOn w I ∧ w 0 = 0 ∧
    (∀ r ∈ I, 0 ≤ w r) ∧ ∀ r ∈ I, 0 < r → 0 < w r

/-- Definition 4.3. Supremum of the extended distance quotient for distinct points of K, with
denominator w of their distance. An empty supremum is zero. -/
def modulusSeminorm {n : ℕ} (K : Set (Point n)) (v : Point n → Point n)
    {D : ℝ≥0∞} {w : ℝ → ℝ} (_hw : is_modulus D w) (_hK : ediam K ≤ D) : ℝ≥0∞ :=
  ⨆ x ∈ K, ⨆ z ∈ K, ⨆ (_ : x ≠ z),
    edist (v x) (v z) / ENNReal.ofReal (w (dist x z))

/-- Definition 4.3. Differentiability on U and a finite gradient seminorm for the specified
modulus on every K compactly contained in U. -/
def c1_mod_loc {n : ℕ} (U : Set (Point n)) (u : Point n → ℝ)
    {w : ℝ → ℝ} (hw : is_modulus (ediam U) w) : Prop :=
  (∀ x ∈ U, DifferentiableAt ℝ u x) ∧
  ∀ K : Set (Point n), ∀ hK : inside K U,
    modulusSeminorm K (gradient u) hw (ediam_mono (subset_closure.trans hK.2)) < ⊤

/-- One fixed slope b gives affine error at most M r w(r) on each open ball centered at y for 0
< r ≤ R. -/
def expands_at {n : ℕ} (u : Point n → ℝ) (w : ℝ → ℝ) (R M : ℝ) (y b : Point n) : Prop :=
  ∀ r : ℝ, 0 < r → r ≤ R → ∀ x ∈ ball y r,
    affineError u y b x ≤ M * r * w r

/-- Equation (6.1). On 0 < s < r ≤ R, the nonnegative E obeys a decay inequality with additive
error A r^η. No continuity or monotonicity is imposed. -/
def recurrence {R : ℝ} (C₀ β A η : ℝ) (E : Ioc (0 : ℝ) R → ℝ≥0) : Prop :=
  ∀ s r : Ioc (0 : ℝ) R, s.val < r.val →
    (E s : ℝ) ≤ C₀ * (s.val / r.val) ^ β * (E r : ℝ) + A * r.val ^ η

/-! ## Homogeneous estimates and comparison -/

/-- Theorem 2.2. One uniform pair for local regularity and affine approximation. -/
theorem homogeneous_estimate :
    ∀ (n : ℕ) (l L : ℝ), 2 ≤ n → 0 < l → l ≤ L →
    ∃ α H : ℝ, 0 < α ∧ α < 1 ∧ 1 ≤ H ∧
      ∀ G : Sym n → ℝ, in_family l L G →
      ∀ h : Point n → ℝ, (∃ M : ℝ, ∀ x ∈ ball (0 : Point n) 1, |h x| ≤ M) →
        homogeneous_solution G (ball 0 1) h →
        c1_holder_loc (ball 0 1) h α ∧
        ∀ r : ℝ, 0 < r → r < 1 →
          excess (ball 0 r) h ≤ ENNReal.ofReal (H * r ^ (1 + α)) *
            eLpNorm h ⊤ (volume.restrict (ball 0 1)) :=
  EndpointFN.homogeneous_estimate

/-- Lemma 3.1. Comparison on the unit ball with equal boundary values. -/
theorem homogeneous_replacement :
    ∀ (n : ℕ) (l L p : ℝ), 2 ≤ n → 0 < l → l ≤ L → (n : ℝ) ≤ p →
    ∃ C : ℝ, 0 < C ∧
      ∀ G : Sym n → ℝ, in_family l L G →
      ∀ g w h : Point n → ℝ,
        MemLp g (ENNReal.ofReal p) (volume.restrict (ball 0 1)) →
        ContinuousOn w (closedBall 0 1) → ContinuousOn h (closedBall 0 1) →
        lp_solution p G (ball 0 1) w g → homogeneous_solution G (ball 0 1) h →
        EqOn w h (frontier (ball 0 1)) →
        eLpNorm (w - h) ⊤ (volume.restrict (ball 0 1)) ≤
          ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal p) (volume.restrict (ball 0 1)) :=
  EndpointFN.homogeneous_replacement

/-- Lemma 3.2. The homogeneous pair and the two-scale excess inequality. -/
theorem two_scale :
    ∀ (n : ℕ) (l L : ℝ), 2 ≤ n → 0 < l → l ≤ L →
    ∃ α H : ℝ, 0 < α ∧ α < 1 ∧ 1 ≤ H ∧
      (∀ G : Sym n → ℝ, in_family l L G →
       ∀ h : Point n → ℝ, (∃ M : ℝ, ∀ x ∈ ball (0 : Point n) 1, |h x| ≤ M) →
         homogeneous_solution G (ball 0 1) h →
         c1_holder_loc (ball 0 1) h α ∧
         ∀ r : ℝ, 0 < r → r < 1 →
           excess (ball 0 r) h ≤ ENNReal.ofReal (H * r ^ (1 + α)) *
             eLpNorm h ⊤ (volume.restrict (ball 0 1))) ∧
      (∀ p : ℝ, (n : ℝ) ≤ p →
       ∃ C : ℝ, 0 < C ∧
         ∀ F : Sym n → ℝ, in_family l L F →
         ∀ (x₀ : Point n) (R : ℝ), 0 < R → ∀ u f : Point n → ℝ,
           ContinuousOn u (closedBall x₀ R) →
           MemLp f (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) →
           lp_solution p F (ball x₀ R) u f →
           ∀ s r : ℝ, 0 < s → s < r → r ≤ R →
             excess (ball x₀ s) u ≤
               ENNReal.ofReal (H * (s / r) ^ (1 + α)) * excess (ball x₀ r) u +
               ENNReal.ofReal (C * r ^ (2 - (n : ℝ) / p)) *
                 eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball x₀ r))) :=
  EndpointFN.two_scale

/-! ## Logarithmic regime and the expansion lemma -/

/-- Theorem 4.1. The homogeneous pair and the log Taylor estimate. -/
theorem pointwise_log :
    ∀ (n : ℕ) (l L : ℝ), 2 ≤ n → 0 < l → l ≤ L →
    ∃ α H : ℝ, 0 < α ∧ α < 1 ∧ 1 ≤ H ∧
      (∀ G : Sym n → ℝ, in_family l L G →
       ∀ h : Point n → ℝ, (∃ M : ℝ, ∀ x ∈ ball (0 : Point n) 1, |h x| ≤ M) →
         homogeneous_solution G (ball 0 1) h →
         c1_holder_loc (ball 0 1) h α ∧
         ∀ r : ℝ, 0 < r → r < 1 →
           excess (ball 0 r) h ≤ ENNReal.ofReal (H * r ^ (1 + α)) *
             eLpNorm h ⊤ (volume.restrict (ball 0 1))) ∧
      (∀ p : ℝ, (n : ℝ) < p → α < 1 - (n : ℝ) / p →
       ∀ Q m : ℝ, 1 < Q → Q ≤ (2 - (n : ℝ) / p) / (1 + α) →
         0 < m → H * Q ^ (-m) < 1 →
       ∃ C : ℝ, 0 < C ∧
         ∀ F : Sym n → ℝ, in_family l L F →
         ∀ (x₀ : Point n) (R : ℝ), 0 < R → ∀ u f : Point n → ℝ,
           ContinuousOn u (closedBall x₀ R) →
           MemLp f (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) →
           lp_solution p F (ball x₀ R) u f →
           ∃ b : Point n, HasGradientAt u b x₀ ∧
             affineError u x₀ b x₀ = 0 ∧
             ∀ x ∈ ball x₀ R, x ≠ x₀ →
               let d := dist x x₀
               let θ := excess (ball x₀ R) u / ENNReal.ofReal (R ^ (1 + α)) +
                 ENNReal.ofReal (R ^ (1 - (n : ℝ) / p - α)) *
                 eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball x₀ R))
               ENNReal.ofReal (affineError u x₀ b x) ≤
                 ENNReal.ofReal (C * d ^ (1 + α) * (1 + Real.log (R / d)) ^ m) * θ) :=
  EndpointFN.pointwise_log

/-- Remark 4.2. Quantitative homogeneous input for a class of operators. -/
theorem class_pointwise_log :
    ∀ (n : ℕ) (l L : ℝ), 2 ≤ n → 0 < l → l ≤ L →
    ∀ α H : ℝ, 0 < α → α < 1 → 1 ≤ H →
    ∀ p : ℝ, (n : ℝ) < p → α < 1 - (n : ℝ) / p →
    ∀ Q m : ℝ, 1 < Q → Q ≤ (2 - (n : ℝ) / p) / (1 + α) →
      0 < m → H * Q ^ (-m) < 1 →
    ∃ C : ℝ, 0 < C ∧
      ∀ S : Set (Sym n → ℝ), (∀ G ∈ S, in_family l L G) →
        (∀ G ∈ S, ∀ h : Point n → ℝ,
          (∃ M : ℝ, ∀ x ∈ ball (0 : Point n) 1, |h x| ≤ M) →
          homogeneous_solution G (ball 0 1) h →
          ∀ r : ℝ, 0 < r → r < 1 →
            excess (ball 0 r) h ≤ ENNReal.ofReal (H * r ^ (1 + α)) *
              eLpNorm h ⊤ (volume.restrict (ball 0 1))) →
        ∀ F ∈ S,
        ∀ (x₀ : Point n) (R : ℝ), 0 < R → ∀ u f : Point n → ℝ,
          ContinuousOn u (closedBall x₀ R) →
          MemLp f (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) →
          lp_solution p F (ball x₀ R) u f →
          ∃ b : Point n, HasGradientAt u b x₀ ∧
            affineError u x₀ b x₀ = 0 ∧
            ∀ x ∈ ball x₀ R, x ≠ x₀ →
              let d := dist x x₀
              let θ := excess (ball x₀ R) u / ENNReal.ofReal (R ^ (1 + α)) +
                ENNReal.ofReal (R ^ (1 - (n : ℝ) / p - α)) *
                eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball x₀ R))
              ENNReal.ofReal (affineError u x₀ b x) ≤
                ENNReal.ofReal (C * d ^ (1 + α) * (1 + Real.log (R / d)) ^ m) * θ :=
  EndpointFN.class_pointwise_log

/-- Lemma 4.4. The same slopes give differentiability and both bounds, with a local consequence. -/
theorem gradient_of_expansions :
    ∀ n : ℕ, 2 ≤ n → ∃ C : ℝ, 0 < C ∧
    ∀ U : Set (Point n), IsOpen U → ∀ (w : ℝ → ℝ) (hw : is_modulus (ediam U) w),
    ∀ u : Point n → ℝ, MemLp u ⊤ (volume.restrict U) →
      (∀ (K : Set (Point n)) (hK : inside K U) (R : ℝ), 0 < R →
        (∀ y ∈ K, ball y R ⊆ U) →
        ∀ M : ℝ, 0 ≤ M → ∀ b : Point n → Point n,
          (∀ y ∈ K, expands_at u w R M y (b y)) →
          (∀ y ∈ K, HasGradientAt u (b y) y) ∧
          (∀ x ∈ K, ∀ z ∈ K, 0 < dist x z → dist x z < R / 4 →
            ‖gradient u x - gradient u z‖ ≤ C * M * w (dist x z)) ∧
          ContinuousOn (gradient u) K ∧
          (let N := modulusSeminorm K (gradient u) hw (ediam_mono (subset_closure.trans hK.2))
           N < ⊤ ∧ (K = ∅ → N = 0) ∧ (K.Nonempty →
             N ≤ ENNReal.ofReal (C * M) + ENNReal.ofReal (C / w (R / 4)) *
               (eLpNorm u ⊤ (volume.restrict U) / ENNReal.ofReal R +
                 ENNReal.ofReal (M * w R))))) ∧
      ((∀ K : Set (Point n), inside K U →
          ∃ R M : ℝ, 0 < R ∧ 0 ≤ M ∧
            (∀ y ∈ K, ball y R ⊆ U) ∧
            ∀ y ∈ K, ∃ b : Point n, expands_at u w R M y b) →
        c1_mod_loc U u hw) :=
  EndpointFN.gradient_of_expansions

/-- Corollary 4.5. Uniform interior gradient estimate with the homogeneous pair. -/
theorem interior_gradient_log :
    ∀ (n : ℕ) (l L : ℝ), 2 ≤ n → 0 < l → l ≤ L →
    ∃ α H : ℝ, 0 < α ∧ α < 1 ∧ 1 ≤ H ∧
      (∀ G : Sym n → ℝ, in_family l L G →
       ∀ h : Point n → ℝ, (∃ M : ℝ, ∀ x ∈ ball (0 : Point n) 1, |h x| ≤ M) →
         homogeneous_solution G (ball 0 1) h →
         c1_holder_loc (ball 0 1) h α ∧
         ∀ r : ℝ, 0 < r → r < 1 →
           excess (ball 0 r) h ≤ ENNReal.ofReal (H * r ^ (1 + α)) *
             eLpNorm h ⊤ (volume.restrict (ball 0 1))) ∧
      (∀ p : ℝ, (n : ℝ) < p → α < 1 - (n : ℝ) / p →
       ∀ Q m : ℝ, 1 < Q → Q ≤ (2 - (n : ℝ) / p) / (1 + α) →
         0 < m → H * Q ^ (-m) < 1 →
       ∃ C : ℝ → ℝ, (∀ t : ℝ, 0 < t → 0 < C t) ∧
         ∀ F : Sym n → ℝ, in_family l L F →
         ∀ U : Set (Point n), IsOpen U → ∀ u f : Point n → ℝ,
           MemLp f (ENNReal.ofReal p) (volume.restrict U) → lp_solution p F U u f →
           (∀ y ∈ U, DifferentiableAt ℝ u y) ∧
           ∀ K : Set (Point n), inside K U →
             let ρ := interiorRadius K U
             let D := Metric.diam K + 2 * ρ
             ∀ x ∈ K, ∀ z ∈ K, x ≠ z →
               let d := dist x z
               edist (gradient u x) (gradient u z) ≤
                 ENNReal.ofReal (C ρ⁻¹ * d ^ α * (1 + Real.log (D / d)) ^ m) *
                   (eLpNorm u ⊤ (volume.restrict U) +
                     eLpNorm f (ENNReal.ofReal p) (volume.restrict U))) :=
  EndpointFN.interior_gradient_log

/-! ## Critical regime -/

/-- Theorem 5.1. The homogeneous pair and the critical Taylor estimate. -/
theorem pointwise_critical :
    ∀ (n : ℕ) (l L : ℝ), 2 ≤ n → 0 < l → l ≤ L →
    ∃ α H : ℝ, 0 < α ∧ α < 1 ∧ 1 ≤ H ∧
      (∀ G : Sym n → ℝ, in_family l L G →
       ∀ h : Point n → ℝ, (∃ M : ℝ, ∀ x ∈ ball (0 : Point n) 1, |h x| ≤ M) →
         homogeneous_solution G (ball 0 1) h →
         c1_holder_loc (ball 0 1) h α ∧
         ∀ r : ℝ, 0 < r → r < 1 →
           excess (ball 0 r) h ≤ ENNReal.ofReal (H * r ^ (1 + α)) *
             eLpNorm h ⊤ (volume.restrict (ball 0 1))) ∧
      (∀ p : ℝ, (n : ℝ) < p → α = 1 - (n : ℝ) / p →
       ∀ A : ℝ, 0 < A → H * Real.exp (-A) < 1 → 2 * (1 + α) < A →
       ∃ C : ℝ, 0 < C ∧
         ∀ F : Sym n → ℝ, in_family l L F →
         ∀ (x₀ : Point n) (R : ℝ), 0 < R → ∀ u f : Point n → ℝ,
           ContinuousOn u (closedBall x₀ R) →
           MemLp f (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) →
           lp_solution p F (ball x₀ R) u f →
           ∃ b : Point n, HasGradientAt u b x₀ ∧
             affineError u x₀ b x₀ = 0 ∧
             ∀ x ∈ ball x₀ R, x ≠ x₀ →
               let d := dist x x₀
               let θ := excess (ball x₀ R) u / ENNReal.ofReal (R ^ (1 + α)) +
                 eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball x₀ R))
               ENNReal.ofReal (affineError u x₀ b x) ≤
                 ENNReal.ofReal (C * d ^ (1 + α) * Real.exp (A * Real.sqrt (1 + Real.log (R / d)))) * θ) :=
  EndpointFN.pointwise_critical

/-- Remark 5.2. Quantitative homogeneous input for a class of operators. -/
theorem class_pointwise_critical :
    ∀ (n : ℕ) (l L : ℝ), 2 ≤ n → 0 < l → l ≤ L →
    ∀ α H : ℝ, 0 < α → α < 1 → 1 ≤ H →
    ∀ p : ℝ, (n : ℝ) < p → α = 1 - (n : ℝ) / p →
    ∀ A : ℝ, 0 < A → H * Real.exp (-A) < 1 → 2 * (1 + α) < A →
    ∃ C : ℝ, 0 < C ∧
      ∀ S : Set (Sym n → ℝ), (∀ G ∈ S, in_family l L G) →
        (∀ G ∈ S, ∀ h : Point n → ℝ,
          (∃ M : ℝ, ∀ x ∈ ball (0 : Point n) 1, |h x| ≤ M) →
          homogeneous_solution G (ball 0 1) h →
          ∀ r : ℝ, 0 < r → r < 1 →
            excess (ball 0 r) h ≤ ENNReal.ofReal (H * r ^ (1 + α)) *
              eLpNorm h ⊤ (volume.restrict (ball 0 1))) →
        ∀ F ∈ S,
        ∀ (x₀ : Point n) (R : ℝ), 0 < R → ∀ u f : Point n → ℝ,
          ContinuousOn u (closedBall x₀ R) →
          MemLp f (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) →
          lp_solution p F (ball x₀ R) u f →
          ∃ b : Point n, HasGradientAt u b x₀ ∧
            affineError u x₀ b x₀ = 0 ∧
            ∀ x ∈ ball x₀ R, x ≠ x₀ →
              let d := dist x x₀
              let θ := excess (ball x₀ R) u / ENNReal.ofReal (R ^ (1 + α)) +
                eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball x₀ R))
              ENNReal.ofReal (affineError u x₀ b x) ≤
                ENNReal.ofReal (C * d ^ (1 + α) * Real.exp (A * Real.sqrt (1 + Real.log (R / d)))) * θ :=
  EndpointFN.class_pointwise_critical

/-- Corollary 5.3. Uniform interior gradient estimate with the homogeneous pair. -/
theorem interior_gradient_critical :
    ∀ (n : ℕ) (l L : ℝ), 2 ≤ n → 0 < l → l ≤ L →
    ∃ α H : ℝ, 0 < α ∧ α < 1 ∧ 1 ≤ H ∧
      (∀ G : Sym n → ℝ, in_family l L G →
       ∀ h : Point n → ℝ, (∃ M : ℝ, ∀ x ∈ ball (0 : Point n) 1, |h x| ≤ M) →
         homogeneous_solution G (ball 0 1) h →
         c1_holder_loc (ball 0 1) h α ∧
         ∀ r : ℝ, 0 < r → r < 1 →
           excess (ball 0 r) h ≤ ENNReal.ofReal (H * r ^ (1 + α)) *
             eLpNorm h ⊤ (volume.restrict (ball 0 1))) ∧
      (∀ p : ℝ, (n : ℝ) < p → α = 1 - (n : ℝ) / p →
       ∀ A : ℝ, 0 < A → H * Real.exp (-A) < 1 → 2 * (1 + α) < A →
       ∃ C : ℝ → ℝ, (∀ t : ℝ, 0 < t → 0 < C t) ∧
         ∀ F : Sym n → ℝ, in_family l L F →
         ∀ U : Set (Point n), IsOpen U → ∀ u f : Point n → ℝ,
           MemLp f (ENNReal.ofReal p) (volume.restrict U) → lp_solution p F U u f →
           (∀ y ∈ U, DifferentiableAt ℝ u y) ∧
           ∀ K : Set (Point n), inside K U →
             let ρ := interiorRadius K U
             let D := Metric.diam K + 2 * ρ
             ∀ x ∈ K, ∀ z ∈ K, x ≠ z →
               let d := dist x z
               edist (gradient u x) (gradient u z) ≤
                 ENNReal.ofReal (C ρ⁻¹ * d ^ α * Real.exp (A * Real.sqrt (1 + Real.log (D / d)))) *
                   (eLpNorm u ⊤ (volume.restrict U) +
                     eLpNorm f (ENNReal.ofReal p) (volume.restrict U))) :=
  EndpointFN.interior_gradient_critical

/-! ## Iteration -/

/-- Theorem 6.1. Supercritical forcing and logarithmic scales. -/
theorem campanato_log :
    ∀ C₀ β η Q m : ℝ, 1 ≤ C₀ → 0 < β → β < η → 1 < Q → Q ≤ η / β →
    0 < m → C₀ * Q ^ (-m) < 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ (R A : ℝ) (hR : 0 < R), 0 ≤ A →
      ∀ E : Ioc (0 : ℝ) R → ℝ≥0, recurrence C₀ β A η E →
      ∀ s : Ioc (0 : ℝ) R,
        (E s : ℝ) ≤ C * ((E ⟨R, hR, le_rfl⟩ : ℝ) / R ^ β + A * R ^ (η - β)) *
          s.val ^ β * logWeight s ^ m :=
  EndpointFN.campanato_log

/-- Theorem 6.2. Critical forcing and square-logarithmic scales. -/
theorem campanato_critical :
    ∀ C₀ β B : ℝ, 1 ≤ C₀ → 0 < β → 0 < B → C₀ * Real.exp (-B) < 1 → 2 * β < B →
    ∃ C : ℝ, 0 < C ∧ ∀ (R A : ℝ) (hR : 0 < R), 0 ≤ A →
      ∀ E : Ioc (0 : ℝ) R → ℝ≥0, recurrence C₀ β A β E →
      ∀ s : Ioc (0 : ℝ) R,
        (E s : ℝ) ≤ C * ((E ⟨R, hR, le_rfl⟩ : ℝ) / R ^ β + A) *
          s.val ^ β * Real.exp (B * Real.sqrt (logWeight s)) :=
  EndpointFN.campanato_critical

/-! ## Singular profiles -/

/-- Proposition 7.1 with the sign correction. The radial bound is for nonnegative
multipliers. At the critical p the first logarithmic source is locally weak Lᵖ but
not locally Lᵖ for m = 1, and fails even local weak Lᵖ for m > 1. The iterated-log
source belongs to local Lᵖ for every real m. -/
theorem singular_profile_test :
    ∀ (n : ℕ) (l L α : ℝ), 2 ≤ n → 0 < l → l ≤ L → 0 < α → α < 1 →
    ∀ F : Sym n → ℝ, elliptic l L F →
    (∀ (t : ℝ) (X : Sym n), 0 < t → F (t • X) = t * F X) →
    let U := ball (0 : Point n) 1
    let V := U \ {0}
    ∀ h : Point n → ℝ, (∃ x ∈ V, h x ≠ 0) → ContDiffOn ℝ ∞ h V →
    classical_source F V h (fun _ => 0) →
    (∀ (t : ℝ) (x : Point n), 0 < t → x ∈ V → t • x ∈ V →
      h (t • x) = t ^ (1 + α) * h x) →
    (∀ φ : ℝ → ℝ, ContDiffOn ℝ 2 φ (Ioo (0 : ℝ) 1) →
      (∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ φ r) →
      ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ x ∈ V, ‖x‖ < δ →
        ∃ H : Sym n, has_hessian (fun y => h y * φ ‖y‖) x H ∧
          |F H| ≤ C * (‖x‖ ^ α * |deriv φ ‖x‖| +
            ‖x‖ ^ (1 + α) * |deriv (deriv φ) ‖x‖|)) ∧
    (let p := (n : ℝ) / (1 - α)
     1 - (n : ℝ) / p = α ∧
     ∀ m : ℝ,
       ∀ v w : Point n → ℝ,
         (∀ x ∈ V, v x = h x * (1 + Real.log (1 / ‖x‖)) ^ m) →
         (∀ x ∈ V, w x = h x * Real.log (1 + Real.log (1 / ‖x‖)) ^ m) →
         ∃ g k : Point n → ℝ,
           classical_source F V v g ∧ classical_source F V w k ∧
           (∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
             ∀ x ∈ V, ‖x‖ < δ →
               let b := 1 + Real.log (1 / ‖x‖)
               |g x| ≤ C * ‖x‖ ^ (α - 1) * b ^ (m - 1) ∧
               |k x| ≤ C * ‖x‖ ^ (α - 1) * Real.log b ^ (m - 1) / b) ∧
           (m = 1 → local_weak_lp p U g ∧ ¬ local_lp p U g) ∧
           (1 < m → ¬ local_weak_lp p U g) ∧ local_lp p U k ∧
           (0 < m →
             let w₀ := ({0}ᶜ : Set (Point n)).indicator w
             w₀ 0 = 0 ∧ HasGradientAt w₀ 0 0 ∧
             ∀ M ε : ℝ, 0 < ε → ∃ x ∈ V, ‖x‖ < ε ∧
               M < |w₀ x| / ‖x‖ ^ (1 + α))) :=
  EndpointFN.singular_profile_test

/-! ## Simultaneous choice of constants -/

/-- Theorems 2.2, 4.1, 5.1, Lemma 3.2 and Corollaries 4.5, 5.3 with a single pair α, H. -/
theorem endpoint_family :
    ∀ (n : ℕ) (l L : ℝ), 2 ≤ n → 0 < l → l ≤ L →
    ∃ α H : ℝ, 0 < α ∧ α < 1 ∧ 1 ≤ H ∧
      (∀ G : Sym n → ℝ, in_family l L G →
       ∀ h : Point n → ℝ, (∃ M : ℝ, ∀ x ∈ ball (0 : Point n) 1, |h x| ≤ M) →
         homogeneous_solution G (ball 0 1) h →
         c1_holder_loc (ball 0 1) h α ∧
         ∀ r : ℝ, 0 < r → r < 1 →
           excess (ball 0 r) h ≤ ENNReal.ofReal (H * r ^ (1 + α)) *
             eLpNorm h ⊤ (volume.restrict (ball 0 1))) ∧
      (∀ p : ℝ, (n : ℝ) ≤ p →
       ∃ C : ℝ, 0 < C ∧
         ∀ F : Sym n → ℝ, in_family l L F →
         ∀ (x₀ : Point n) (R : ℝ), 0 < R → ∀ u f : Point n → ℝ,
           ContinuousOn u (closedBall x₀ R) →
           MemLp f (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) →
           lp_solution p F (ball x₀ R) u f →
           ∀ s r : ℝ, 0 < s → s < r → r ≤ R →
             excess (ball x₀ s) u ≤
               ENNReal.ofReal (H * (s / r) ^ (1 + α)) * excess (ball x₀ r) u +
               ENNReal.ofReal (C * r ^ (2 - (n : ℝ) / p)) *
                 eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball x₀ r))) ∧
      (∀ p : ℝ, (n : ℝ) < p → α < 1 - (n : ℝ) / p →
       ∀ Q m : ℝ, 1 < Q → Q ≤ (2 - (n : ℝ) / p) / (1 + α) →
         0 < m → H * Q ^ (-m) < 1 →
       ∃ C : ℝ, 0 < C ∧
         ∀ F : Sym n → ℝ, in_family l L F →
         ∀ (x₀ : Point n) (R : ℝ), 0 < R → ∀ u f : Point n → ℝ,
           ContinuousOn u (closedBall x₀ R) →
           MemLp f (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) →
           lp_solution p F (ball x₀ R) u f →
           ∃ b : Point n, HasGradientAt u b x₀ ∧
             affineError u x₀ b x₀ = 0 ∧
             ∀ x ∈ ball x₀ R, x ≠ x₀ →
               let d := dist x x₀
               let θ := excess (ball x₀ R) u / ENNReal.ofReal (R ^ (1 + α)) +
                 ENNReal.ofReal (R ^ (1 - (n : ℝ) / p - α)) *
                 eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball x₀ R))
               ENNReal.ofReal (affineError u x₀ b x) ≤
                 ENNReal.ofReal (C * d ^ (1 + α) * (1 + Real.log (R / d)) ^ m) * θ) ∧
      (∀ p : ℝ, (n : ℝ) < p → α < 1 - (n : ℝ) / p →
       ∀ Q m : ℝ, 1 < Q → Q ≤ (2 - (n : ℝ) / p) / (1 + α) →
         0 < m → H * Q ^ (-m) < 1 →
       ∃ C : ℝ → ℝ, (∀ t : ℝ, 0 < t → 0 < C t) ∧
         ∀ F : Sym n → ℝ, in_family l L F →
         ∀ U : Set (Point n), IsOpen U → ∀ u f : Point n → ℝ,
           MemLp f (ENNReal.ofReal p) (volume.restrict U) → lp_solution p F U u f →
           (∀ y ∈ U, DifferentiableAt ℝ u y) ∧
           ∀ K : Set (Point n), inside K U →
             let ρ := interiorRadius K U
             let D := Metric.diam K + 2 * ρ
             ∀ x ∈ K, ∀ z ∈ K, x ≠ z →
               let d := dist x z
               edist (gradient u x) (gradient u z) ≤
                 ENNReal.ofReal (C ρ⁻¹ * d ^ α * (1 + Real.log (D / d)) ^ m) *
                   (eLpNorm u ⊤ (volume.restrict U) +
                     eLpNorm f (ENNReal.ofReal p) (volume.restrict U))) ∧
      (∀ p : ℝ, (n : ℝ) < p → α = 1 - (n : ℝ) / p →
       ∀ A : ℝ, 0 < A → H * Real.exp (-A) < 1 → 2 * (1 + α) < A →
       ∃ C : ℝ, 0 < C ∧
         ∀ F : Sym n → ℝ, in_family l L F →
         ∀ (x₀ : Point n) (R : ℝ), 0 < R → ∀ u f : Point n → ℝ,
           ContinuousOn u (closedBall x₀ R) →
           MemLp f (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) →
           lp_solution p F (ball x₀ R) u f →
           ∃ b : Point n, HasGradientAt u b x₀ ∧
             affineError u x₀ b x₀ = 0 ∧
             ∀ x ∈ ball x₀ R, x ≠ x₀ →
               let d := dist x x₀
               let θ := excess (ball x₀ R) u / ENNReal.ofReal (R ^ (1 + α)) +
                 eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball x₀ R))
               ENNReal.ofReal (affineError u x₀ b x) ≤
                 ENNReal.ofReal (C * d ^ (1 + α) * Real.exp (A * Real.sqrt (1 + Real.log (R / d)))) * θ) ∧
      (∀ p : ℝ, (n : ℝ) < p → α = 1 - (n : ℝ) / p →
       ∀ A : ℝ, 0 < A → H * Real.exp (-A) < 1 → 2 * (1 + α) < A →
       ∃ C : ℝ → ℝ, (∀ t : ℝ, 0 < t → 0 < C t) ∧
         ∀ F : Sym n → ℝ, in_family l L F →
         ∀ U : Set (Point n), IsOpen U → ∀ u f : Point n → ℝ,
           MemLp f (ENNReal.ofReal p) (volume.restrict U) → lp_solution p F U u f →
           (∀ y ∈ U, DifferentiableAt ℝ u y) ∧
           ∀ K : Set (Point n), inside K U →
             let ρ := interiorRadius K U
             let D := Metric.diam K + 2 * ρ
             ∀ x ∈ K, ∀ z ∈ K, x ≠ z →
               let d := dist x z
               edist (gradient u x) (gradient u z) ≤
                 ENNReal.ofReal (C ρ⁻¹ * d ^ α * Real.exp (A * Real.sqrt (1 + Real.log (D / d)))) *
                   (eLpNorm u ⊤ (volume.restrict U) +
                     eLpNorm f (ENNReal.ofReal p) (volume.restrict U))) :=
  EndpointFN.endpoint_family

/-! ## Further results on the solution notions, local estimates and radial profiles -/

/-- §§2–3. Changing the source on a null set preserves the Lᵖ solution predicate. -/
theorem V3_ae_invariance :
    ∀ (n : ℕ) (p : ℝ) (F : Sym n → ℝ) (U : Set (Point n))
      (u f g : Point n → ℝ), f =ᵐ[volume.restrict U] g →
      (lp_solution p F U u f ↔ lp_solution p F U u g) :=
  EndpointFN.Foundation.V3_ae_invariance

/-- §§2–3. At zero data the Lᵖ and classical-test notions agree for p ≥ n. -/
theorem V3_zero_equivalence :
    ∀ (n : ℕ) (l L p : ℝ), 2 ≤ n → 0 < l → l ≤ L → (n : ℝ) ≤ p →
    ∀ F : Sym n → ℝ, in_family l L F →
    ∀ U : Set (Point n), IsOpen U → ∀ u : Point n → ℝ,
      lp_solution p F U u (fun _ => 0) ↔ homogeneous_solution F U u :=
  EndpointFN.Foundation.V3_zero_equivalence

/-- Introduction and Theorem 4.1. One slope controls every smaller open ball in the strict regime, given homogeneous decay. -/
theorem Intro_ball_log :
    ∀ (n : ℕ) (l L : ℝ), 2 ≤ n → 0 < l → l ≤ L →
    ∀ α H : ℝ, 0 < α → α < 1 → 1 ≤ H →
      (∀ G : Sym n → ℝ, in_family l L G →
       ∀ h : Point n → ℝ, (∃ M : ℝ, ∀ x ∈ ball (0 : Point n) 1, |h x| ≤ M) →
         homogeneous_solution G (ball 0 1) h →
         ∀ r : ℝ, 0 < r → r < 1 →
           excess (ball 0 r) h ≤ ENNReal.ofReal (H * r ^ (1 + α)) *
             eLpNorm h ⊤ (volume.restrict (ball 0 1))) →
      (∀ p : ℝ, (n : ℝ) < p → α < 1 - (n : ℝ) / p →
       ∀ Q m : ℝ, 1 < Q → Q ≤ (2 - (n : ℝ) / p) / (1 + α) →
         0 < m → H * Q ^ (-m) < 1 →
       ∃ C : ℝ, 0 < C ∧
         ∀ F : Sym n → ℝ, in_family l L F →
         ∀ (x₀ : Point n) (R : ℝ), 0 < R → ∀ u f : Point n → ℝ,
           ContinuousOn u (closedBall x₀ R) →
           MemLp f (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) →
           lp_solution p F (ball x₀ R) u f →
           ∃ b : Point n, HasGradientAt u b x₀ ∧
             affineError u x₀ b x₀ = 0 ∧
             ∀ s : ℝ, 0 < s → s ≤ R → ∀ x ∈ ball x₀ s,
               let θ := excess (ball x₀ R) u / ENNReal.ofReal (R ^ (1 + α)) +
                 ENNReal.ofReal (R ^ (1 - (n : ℝ) / p - α)) *
                 eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball x₀ R))
               ENNReal.ofReal (affineError u x₀ b x) ≤
                 ENNReal.ofReal (C * s ^ (1 + α) * (1 + Real.log (R / s)) ^ m) * θ) :=
  EndpointFN.Endpoint.Intro_ball_log

/-- Introduction and Theorem 5.1. Given homogeneous decay, one slope controls all open balls at
the critical exponent up to and including radius R. -/
theorem Intro_ball_critical :
    ∀ (n : ℕ) (l L : ℝ), 2 ≤ n → 0 < l → l ≤ L →
    ∀ α H : ℝ, 0 < α → α < 1 → 1 ≤ H →
      (∀ G : Sym n → ℝ, in_family l L G →
       ∀ h : Point n → ℝ, (∃ M : ℝ, ∀ x ∈ ball (0 : Point n) 1, |h x| ≤ M) →
         homogeneous_solution G (ball 0 1) h →
         ∀ r : ℝ, 0 < r → r < 1 →
           excess (ball 0 r) h ≤ ENNReal.ofReal (H * r ^ (1 + α)) *
             eLpNorm h ⊤ (volume.restrict (ball 0 1))) →
      (∀ p : ℝ, (n : ℝ) < p → α = 1 - (n : ℝ) / p →
       ∀ A : ℝ, 0 < A → H * Real.exp (-A) < 1 → 2 * (1 + α) < A →
       ∃ C : ℝ, 0 < C ∧
         ∀ F : Sym n → ℝ, in_family l L F →
         ∀ (x₀ : Point n) (R : ℝ), 0 < R → ∀ u f : Point n → ℝ,
           ContinuousOn u (closedBall x₀ R) →
           MemLp f (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) →
           lp_solution p F (ball x₀ R) u f →
           ∃ b : Point n, HasGradientAt u b x₀ ∧
             affineError u x₀ b x₀ = 0 ∧
             ∀ s : ℝ, 0 < s → s ≤ R → ∀ x ∈ ball x₀ s,
               let θ := excess (ball x₀ R) u / ENNReal.ofReal (R ^ (1 + α)) +
                 eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball x₀ R))
               ENNReal.ofReal (affineError u x₀ b x) ≤
                 ENNReal.ofReal (C * s ^ (1 + α) * Real.exp (A * Real.sqrt (1 + Real.log (R / s)))) * θ) :=
  EndpointFN.Endpoint.Intro_ball_critical

/-- Corollary 4.5, localized. Given homogeneous decay, the norms on the union of the 2ρ-balls
centered in K control the gradient modulus. -/
theorem D3_local_log :
    ∀ (n : ℕ) (l L : ℝ), 2 ≤ n → 0 < l → l ≤ L →
    ∀ α H : ℝ, 0 < α → α < 1 → 1 ≤ H →
      (∀ G : Sym n → ℝ, in_family l L G →
       ∀ h : Point n → ℝ, (∃ M : ℝ, ∀ x ∈ ball (0 : Point n) 1, |h x| ≤ M) →
         homogeneous_solution G (ball 0 1) h →
         ∀ r : ℝ, 0 < r → r < 1 →
           excess (ball 0 r) h ≤ ENNReal.ofReal (H * r ^ (1 + α)) *
             eLpNorm h ⊤ (volume.restrict (ball 0 1))) →
      (∀ p : ℝ, (n : ℝ) < p → α < 1 - (n : ℝ) / p →
       ∀ Q m : ℝ, 1 < Q → Q ≤ (2 - (n : ℝ) / p) / (1 + α) →
         0 < m → H * Q ^ (-m) < 1 →
       ∃ C : ℝ → ℝ, (∀ t : ℝ, 0 < t → 0 < C t) ∧
         ∀ F : Sym n → ℝ, in_family l L F →
         ∀ U : Set (Point n), IsOpen U → ∀ u f : Point n → ℝ,
           MemLp f (ENNReal.ofReal p) (volume.restrict U) → lp_solution p F U u f →
           (∀ y ∈ U, DifferentiableAt ℝ u y) ∧
           ∀ K : Set (Point n), inside K U →
             let ρ := interiorRadius K U
             let D := Metric.diam K + 2 * ρ
             let W := ⋃ y ∈ K, ball y (2 * ρ)
             eLpNorm u ⊤ (volume.restrict W) < ⊤ ∧
             eLpNorm f (ENNReal.ofReal p) (volume.restrict W) < ⊤ ∧
             ∀ x ∈ K, ∀ z ∈ K, x ≠ z →
               let d := dist x z
               edist (gradient u x) (gradient u z) ≤
                 ENNReal.ofReal (C ρ⁻¹ * d ^ α * (1 + Real.log (D / d)) ^ m) *
                   (eLpNorm u ⊤ (volume.restrict W) +
                     eLpNorm f (ENNReal.ofReal p) (volume.restrict W))) :=
  EndpointFN.Endpoint.D3_local_log

/-- Corollary 5.3, localized. Given homogeneous decay, the critical estimate uses the same
neighborhood of K and requires no global bound on u. -/
theorem D3_local_critical :
    ∀ (n : ℕ) (l L : ℝ), 2 ≤ n → 0 < l → l ≤ L →
    ∀ α H : ℝ, 0 < α → α < 1 → 1 ≤ H →
      (∀ G : Sym n → ℝ, in_family l L G →
       ∀ h : Point n → ℝ, (∃ M : ℝ, ∀ x ∈ ball (0 : Point n) 1, |h x| ≤ M) →
         homogeneous_solution G (ball 0 1) h →
         ∀ r : ℝ, 0 < r → r < 1 →
           excess (ball 0 r) h ≤ ENNReal.ofReal (H * r ^ (1 + α)) *
             eLpNorm h ⊤ (volume.restrict (ball 0 1))) →
      (∀ p : ℝ, (n : ℝ) < p → α = 1 - (n : ℝ) / p →
       ∀ A : ℝ, 0 < A → H * Real.exp (-A) < 1 → 2 * (1 + α) < A →
       ∃ C : ℝ → ℝ, (∀ t : ℝ, 0 < t → 0 < C t) ∧
         ∀ F : Sym n → ℝ, in_family l L F →
         ∀ U : Set (Point n), IsOpen U → ∀ u f : Point n → ℝ,
           MemLp f (ENNReal.ofReal p) (volume.restrict U) → lp_solution p F U u f →
           (∀ y ∈ U, DifferentiableAt ℝ u y) ∧
           ∀ K : Set (Point n), inside K U →
             let ρ := interiorRadius K U
             let D := Metric.diam K + 2 * ρ
             let W := ⋃ y ∈ K, ball y (2 * ρ)
             eLpNorm u ⊤ (volume.restrict W) < ⊤ ∧
             eLpNorm f (ENNReal.ofReal p) (volume.restrict W) < ⊤ ∧
             ∀ x ∈ K, ∀ z ∈ K, x ≠ z →
               let d := dist x z
               edist (gradient u x) (gradient u z) ≤
                 ENNReal.ofReal (C ρ⁻¹ * d ^ α * Real.exp (A * Real.sqrt (1 + Real.log (D / d)))) *
                   (eLpNorm u ⊤ (volume.restrict W) +
                     eLpNorm f (ENNReal.ofReal p) (volume.restrict W))) :=
  EndpointFN.Endpoint.D3_local_critical

/-- After Proposition 7.1. For the scalar profile, equality in the power test requires p(m − 1) < −1. -/
theorem S4_radial_criterion :
    ∀ (n : ℕ) (α m p : ℝ), 2 ≤ n → 0 < α → α < 1 → 0 < p →
    ∀ g : Point n → ℝ,
      (∀ x ∈ ball (0 : Point n) 1 \ {0},
        g x = ‖x‖ ^ (α - 1) * (1 + Real.log (1 / ‖x‖)) ^ (m - 1)) →
      ((∃ R : ℝ, 0 < R ∧ R < 1 ∧
          MemLp g (ENNReal.ofReal p) (volume.restrict (ball (0 : Point n) R))) ↔
        p * (1 - α) < (n : ℝ) ∨
          (p * (1 - α) = (n : ℝ) ∧ p * (m - 1) < -1)) :=
  EndpointFN.Analysis.S4_radial_criterion

end EndpointFN.Palomar
end
end
