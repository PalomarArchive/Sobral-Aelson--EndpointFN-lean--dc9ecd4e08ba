module

public import EndpointFN.Profile.Definite
public import EndpointFN.Frozen.ClassicalSource
import EndpointFN.Profile.LogCorrection
import EndpointFN.Profile.LogDerivatives
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Lower estimate on a cone for the actual source

The same direction works for every sufficiently small radius. The estimate
comes from the sign of a Hessian difference, without linearizing F or
assuming any differentiability of F.
-/

public section
open Set Metric Filter
open scoped Topology ContDiff
namespace EndpointFN.Profile

variable {n : ℕ} {l L α m : ℝ} {F : Sym n → ℝ} {h v g : Point n → ℝ}

theorem source_cone (hn : 2 ≤ n) (hl : 0 < l) (ha : 0 < α)
    (hF : elliptic l L F)
    (hpos : ∀ (t : ℝ) (X : Sym n), 0 < t → F (t • X) = t * F X)
    (hne : ∃ x ∈ ball (0 : Point n) 1 \ {0}, h x ≠ 0)
    (hh : ContDiffOn ℝ ∞ h (ball 0 1 \ {0}))
    (heq : classical_source F (ball 0 1 \ {0}) h (fun _ => 0))
    (hhom : ∀ (t : ℝ) (x : Point n), 0 < t → x ∈ ball 0 1 \ {0} → t • x ∈ ball 0 1 \ {0} →
      h (t • x) = t ^ (1 + α) * h x)
    (hv : ∀ x ∈ ball (0 : Point n) 1 \ {0}, v x = h x * (1 + Real.log (1 / ‖x‖)) ^ m)
    (hg : classical_source F (ball 0 1 \ {0}) v g)
    (hm : 1 ≤ m) :
    ∃ e : Point n, ‖e‖ = 1 ∧ ∃ c δ ε : ℝ, 0 < c ∧ 0 < δ ∧ 0 < ε ∧
      ∀ x ∈ ball (0 : Point n) 1 \ {0}, ‖x‖ < δ → dist (‖x‖⁻¹ • x) e < ε →
        c * ‖x‖ ^ (α - 1) * (1 + Real.log (1 / ‖x‖)) ^ (m - 1) ≤ |g x| := by
  obtain ⟨e,σ,a,ε,he,hs,hA,hε,hcone⟩ := exists_angular_cone ha hne hh hhom
  have ht : Tendsto (fun r : ℝ => (m-1) / (1 + Real.log (1/r))) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_radial_log
  obtain ⟨δ,hδ,hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (ht (ball_mem_nhds _ hε))
  have hm0 : 0 < m := zero_lt_one.trans_le hm
  refine ⟨e,he,l * (m * 2 ^ (1+α)) * a,δ,ε,by positivity,hδ,hε,?_⟩
  intro x hx hδx hεx
  let r := ‖x‖
  let b := 1 + Real.log (1 / r)
  let P := m * 2 ^ (1+α) * r ^ (α-1) * b ^ (m-1)
  have hr : 0 < r := norm_pos_iff.mpr hx.2
  have hb : 0 < b := zero_lt_one.trans (one_lt_radial_log hr (mem_ball_zero_iff.mp hx.1))
  have hP : 0 < P := by unfold P; positivity
  have ht' : |(m-1) / b| < ε := by
    have hmem : (m-1) / b ∈ ball (0 : ℝ) ε := hsmall (show r ∈ Ioo 0 δ from ⟨hr,hδx⟩)
    simpa only [Real.norm_eq_abs] using mem_ball_zero_iff.mp hmem
  obtain ⟨H,hH,hzero⟩ := heq.2 x hx
  obtain ⟨K,hK,hgK⟩ := hg.2 x hx
  have hloc : v =ᶠ[𝓝 x] (fun y => h y * (1 + Real.log (1 / ‖y‖)) ^ m) := by
    filter_upwards [heq.1.eventually_mem hx] with y hy
    exact hv y hy
  have hY : F ((b ^ m) • H) = 0 := by
    rw [hpos _ _ (Real.rpow_pos_of_pos hb _), ← hzero,mul_zero]
  rw [hgK]
  apply le_trans _ (source_lower_of_definite (X := K) hn hl hF hY
    (mul_pos hP hA).le hs ?_)
  · exact le_of_eq (by unfold P r b; ring)
  intro z hz
  have hq := log_correction hh hhom m hx hH (hessian_congr_germ hloc hK) z
  change P * a ≤ -σ * (z.ofLp ⬝ᵥ (K - (b ^ m) • H).val.mulVec z.ofLp)
  dsimp only at hq
  unfold b r
  rw [hq, mul_left_comm (-σ)]
  exact mul_le_mul_of_nonneg_left (hcone _ _ hεx ht' z hz) hP.le

end EndpointFN.Profile
end
