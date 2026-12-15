module

public import EndpointFN.Foundation.ApertureSet
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-! # Passing to exact contacts under uniform approximation -/

public section

open MeasureTheory Set Filter Metric
open scoped RealInnerProductSpace Topology

namespace EndpointFN.Foundation

variable {n : ℕ} {u : Point n → ℝ} {K B : Set (Point n)} {a D m : ℝ}

theorem volume_le_upper_contacts_of_approx (hc : ContinuousOn u K)
    (hB : IsCompact B) (hBK : B ⊆ K)
    (h : ∀ e > 0, ∃ v : Point n → ℝ, (∀ z ∈ K, u z ≤ v z ∧ v z ≤ u z + e) ∧
      m ≤ volume.real (upper_contacts v K B a D 0)) :
    m ≤ volume.real (upper_contacts u K B a D 0) := by
  let d := fun i : ℕ => 1 / ((i:ℝ)+1)
  let S := fun i => upper_contacts u K B a D (d i)
  have hd (i) : 0 < d i := by unfold d; positivity
  have hk (i) : IsCompact (S i) := isCompact_upper_contacts hc hB hBK _ _ _
  have ha : Antitone S := by
    intro i j hij
    apply upper_contacts_mono le_rfl le_rfl
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hlim := tendsto_measure_iInter_atTop (s := S) (μ := volume)
    (fun i => (hk i).measurableSet.nullMeasurableSet) ha ⟨0,(hk 0).measure_lt_top.ne⟩
  have hs : (⋂ i, S i) ⊆ upper_contacts u K B a D 0 := by
    intro y hy
    have hy' : ∀ i, y ∈ S i := mem_iInter.mp hy
    choose p hp hsup using fun i => (hy' i).2
    obtain ⟨q,hq,φ,hφ,hpq⟩ := (isCompact_closedBall (0:Point n) D).tendsto_subseq
      (x := p) (fun i => mem_closedBall_zero_iff.mpr (hp i))
    refine ⟨(hy' 0).1,q,mem_closedBall_zero_iff.mp hq,?_⟩
    intro z hz
    have he : Tendsto (d ∘ φ) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    exact ge_of_tendsto (((tendsto_const_nhds.add (hpq.inner tendsto_const_nhds)).add
      tendsto_const_nhds).add he) (Eventually.of_forall fun i => hsup (φ i) z hz)
  have hfin := (isCompact_upper_contacts hc hB hBK a D 0).measure_lt_top (μ := volume)
  refine le_trans ?_ (measureReal_mono hs hfin.ne)
  apply ge_of_tendsto ((ENNReal.tendsto_toReal (measure_mono hs |>.trans_lt hfin).ne).comp hlim)
  refine Eventually.of_forall fun i => ?_
  obtain ⟨v,hv,hm⟩ := h (d i) (hd i)
  exact hm.trans (measureReal_mono (upper_contacts_of_close hBK hv) (hk i).measure_lt_top.ne)

end EndpointFN.Foundation
end
