module

public import EndpointFN.Foundation.IncrementIteration
import EndpointFN.Foundation.HolderIteration
import EndpointFN.Foundation.PucciSimilarity
import EndpointFN.Foundation.PucciScaledSublevel
import EndpointFN.Foundation.RangeGain
import EndpointFN.Foundation.SublevelMeasure

/-! # A uniform interior Hölder estimate for the two Pucci inequalities -/

public section

open Set Metric

namespace EndpointFN.Foundation

theorem exists_pucci_holder_estimate (n : ℕ) (l L : ℝ) (hn : 2 ≤ n) (hl : 0 < l)
    (hlL : l ≤ L) :
    ∃ γ K : ℝ, 0 < γ ∧ γ < 1 ∧ 0 < K ∧ pucciHolderEstimate n l L γ K := by
  let P : (Point n → ℝ) → Set (Point n) → Prop :=
    fun u U => ordinary_subsolution (pucci L l) U (-u)
  have hmono : ∀ u U V, P u U → IsOpen V → V ⊆ U → P u V :=
    fun _ _ _ hu hV hs => restrict_ordinary_subsolution hu hV hs
  have hs := exists_scaled_sublevel_of_pucci n l L (exists_sublevel_measure_bound hn hl hlL)
  have hg := exists_uniform_range_gain_of_scaled_sublevel hn P hmono hs
  exact exists_holder_of_range_gain P (pucci_subsolution_similarity l L) hg

end EndpointFN.Foundation
end
