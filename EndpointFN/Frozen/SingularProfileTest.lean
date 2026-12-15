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
public import EndpointFN.Frozen.Point
public import EndpointFN.Frozen.Sym
public import EndpointFN.Frozen.Elliptic
public import EndpointFN.Frozen.HasHessian
public import EndpointFN.Frozen.LocalLp
public import EndpointFN.Frozen.ClassicalSource
public import EndpointFN.Frozen.LocalWeakLp
import EndpointFN.Providers.SingularProfileTest

@[expose] public section
noncomputable section
open MeasureTheory Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff
namespace EndpointFN

/-- Proposition 7.1. The general radial test and both logarithmic families together. -/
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
  by exact EndpointFN.Providers.singular_profile_test
end EndpointFN
end
end
