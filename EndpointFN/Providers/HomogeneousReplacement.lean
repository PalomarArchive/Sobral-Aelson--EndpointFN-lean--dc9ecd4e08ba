module

public import EndpointFN.Frozen.Point
public import EndpointFN.Frozen.Sym
public import EndpointFN.Frozen.InFamily
public import EndpointFN.Frozen.HomogeneousSolution
public import EndpointFN.Frozen.LpSolution
import EndpointFN.Foundation.ReplacementBound

/-! Proof of Lemma 3.1. -/

public section

open MeasureTheory Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff

namespace EndpointFN.Providers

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
  EndpointFN.Foundation.homogeneous_replacement

end EndpointFN.Providers

end
