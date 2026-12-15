module

public import EndpointFN.Foundation.PeanoBarrier
import EndpointFN.Foundation.ContactPeano

/-! # Strong Pucci barriers from two-sided quadratic contacts

The almost everywhere expansion and the weak derivatives are constructed
from the same local quadratic estimate. No measurability of the given slope
field is needed.
-/

public section

open Set Metric MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace EndpointFN.Foundation

/-- The strong barrier witness, including the coordinate weak derivatives,
with a common bound for the value and derivative estimates. -/
theorem strong_barrier_of_quadratic_contacts {n : ℕ} {l L p ρ K : ℝ}
    {U : Set (Point n)} {b v F : Point n → ℝ} {d : Point n → Point n}
    (hp : 1 ≤ p) (hl : 0 < l) (hlL : l ≤ L) (hK : 0 < K)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hb : Continuous b) (hbc : HasCompactSupport b)
    (hU : ball 0 1 ⊆ U) (hu : ordinary_supersolution_rhs (pucci L l) U v (-b))
    (hv : ContinuousOn v (closedBall 0 2))
    (hvb : ∀ x ∈ closedBall 0 1, 0 ≤ v x ∧ v x ≤ K * (eLpNorm b n volume).toReal)
    (hF : eLpNorm F (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤
      ENNReal.ofReal K * (eLpNorm b (ENNReal.ofReal p) volume + eLpNorm b n volume))
    (h : ∀ᵐ x ∂volume.restrict (ball 0 1), ‖d x‖ ≤ F x ∧
      ∀ z, ‖z‖ < ρ → |v (x + z) - v x - ⟪d x, z⟫| ≤ F x * ‖z‖ ^ 2) :
    ∃ (w : Point n → ℝ) (D : Fin n → Point n → ℝ) (H : Point n → Sym n),
      ContinuousOn w (closedBall 0 1) ∧
      (∀ x ∈ closedBall 0 1, 0 ≤ w x ∧ w x ≤ 10 * K * (eLpNorm b n volume).toReal) ∧
      (∀ i, weak_partial (ball 0 1) w (D i) i) ∧
      (∀ i j, weak_partial (ball 0 1) (D i) (fun x => (H x).val i j) j) ∧
      (∀ i, eLpNorm (D i) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤
        ENNReal.ofReal (10 * K) * (eLpNorm b (ENNReal.ofReal p) volume + eLpNorm b n volume)) ∧
      (∀ i j, eLpNorm (fun x => (H x).val i j) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1)) ≤
        ENNReal.ofReal (10 * K) * (eLpNorm b (ENNReal.ofReal p) volume + eLpNorm b n volume)) ∧
      (∀ᵐ x ∂volume.restrict (ball 0 1), pucci L l (H x) ≤ -b x) := by
  obtain ⟨A, hA, hP⟩ := exists_ae_peano_of_quadratic_contacts hv hρ h
  apply strong_barrier_of_peano (d := d) hp hl hlL hK hρ hρ1 hb hbc hU hu hv hvb hF hA
  filter_upwards [h, hP] with x hx hjet
  exact ⟨hx.1, hx.2, hjet⟩

end EndpointFN.Foundation

end
