module

public import EndpointFN.Frozen.InFamily
public import EndpointFN.Frozen.HomogeneousSolution
public import EndpointFN.Frozen.C1HolderLoc
public import EndpointFN.Frozen.Excess
import EndpointFN.Foundation.InteriorGradient
import EndpointFN.Foundation.HomogeneousAffine

/-! # Joint regularity and approximation in Theorem 2.2 -/

public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace EndpointFN.Foundation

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
  by
    intro n l L hn hl hlL
    obtain ⟨α, K, ha, ha', hK, hgrad⟩ := homogeneous_gradient_bound n l L hn hl hlL
    obtain ⟨H, hH, he⟩ := exists_homogeneous_affine_bound n ha ha' hK.le
    refine ⟨α, H, ha, ha', hH, ?_⟩
    intro G hG h hb hu
    obtain ⟨hreg, hgrad'⟩ := hgrad G hG h hb hu
    exact ⟨hreg, he h (memLp_top_of_bounded_homogeneous_solution hb hu).eLpNorm_lt_top
      hreg.1 hgrad'⟩

end EndpointFN.Foundation
end
