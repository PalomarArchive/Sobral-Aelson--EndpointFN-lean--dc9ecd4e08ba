module

public import EndpointFN.Profile.AngularMaximum
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Uniform sign of the normalized Hessian correction

The scalar parameter is (m−1)/L(r), which tends to zero at the pole.
At the extremal direction the limiting form is definite. Compactness in
the test vector gives one neighborhood valid for the entire unit sphere.
-/

@[expose] public section
noncomputable section
open Set Metric Filter
open scoped Topology RealInnerProductSpace ContDiff
namespace EndpointFN.Profile

variable {n : ℕ} {α : ℝ} {h : Point n → ℝ}

def angularForm (h : Point n → ℝ) (d : Point n) (t : ℝ) (z : Point n) : ℝ :=
  -fderiv ℝ h ((1/2 : ℝ) • d) z * ⟪d,z⟫ +
    h ((1/2 : ℝ) • d) * ((2 + t) * ⟪d,z⟫ ^ 2 - ‖z‖ ^ 2)

private theorem angularForm_continuous
    (hh : ContDiffOn ℝ ∞ h (ball 0 1 \ {0})) {e : Point n} (he : ‖e‖ = 1)
    (z : Point n) :
    ContinuousAt (fun p : (Point n × ℝ) × Point n => angularForm h p.1.1 p.1.2 p.2) ((e,0),z) := by
  have ho : IsOpen (ball (0 : Point n) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hy : (1/2 : ℝ) • e ∈ ball (0 : Point n) 1 \ {0} := half_sphere_mem (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num),he,mul_one])
  have hd := hh.contDiffAt (ho.mem_nhds hy)
  have hl : Continuous (fun p : (Point n × ℝ) × Point n => (1/2 : ℝ) • p.1.1) :=
    (continuous_fst.fst).const_smul (1/2 : ℝ)
  have h₁ := hd.continuousAt.comp (f := fun p : (Point n × ℝ) × Point n => (1/2 : ℝ) • p.1.1) (hl.continuousAt (x := ((e,0),z)))
  have h₂ := (hd.continuousAt_fderiv (by simp)).comp (f := fun p : (Point n × ℝ) × Point n => (1/2 : ℝ) • p.1.1) (hl.continuousAt (x := ((e,0),z)))
  have hi : Continuous (fun p : (Point n × ℝ) × Point n => ⟪p.1.1,p.2⟫) :=
    continuous_fst.fst.inner continuous_snd
  exact (((h₂.clm_apply continuous_snd.continuousAt).neg.mul hi.continuousAt).add
    (h₁.mul ((((continuous_const (y := (2 : ℝ))).add continuous_fst.snd).mul
      (hi.pow 2)).sub (continuous_snd.norm.pow 2)).continuousAt))

private theorem angularForm_at_maximum {e : Point n} {σ : ℝ} (ha : 0 < α)
    (hA : 0 < σ * h ((1/2 : ℝ) • e))
    (hd : ∀ z : Point n, σ * (1/2 * fderiv ℝ h ((1/2 : ℝ) • e) z) =
        (1 + α) * (σ * h ((1/2 : ℝ) • e)) * ⟪e,z⟫)
    {z : Point n} (hz : ‖z‖ = 1) :
    σ * h ((1/2 : ℝ) • e) / 2 < -σ * angularForm h e 0 z := by
  unfold angularForm
  rw [hz]
  have hp := mul_nonneg (mul_pos ha hA).le (sq_nonneg ⟪e,z⟫)
  linarith only [hp,hA,congrArg (fun a : ℝ => a * ⟪e,z⟫) (hd z)]

theorem exists_angular_cone (ha : 0 < α)
    (hne : ∃ x ∈ ball (0 : Point n) 1 \ {0}, h x ≠ 0)
    (hh : ContDiffOn ℝ ∞ h (ball 0 1 \ {0}))
    (hhom : ∀ (t : ℝ) (x : Point n), 0 < t → x ∈ ball 0 1 \ {0} → t • x ∈ ball 0 1 \ {0} →
      h (t • x) = t ^ (1 + α) * h x) :
    ∃ (e : Point n) (σ a ε : ℝ), ‖e‖ = 1 ∧ (σ = 1 ∨ σ = -1) ∧
      0 < a ∧ 0 < ε ∧ ∀ (d : Point n) (t : ℝ), dist d e < ε → |t| < ε →
        ∀ z : Point n, ‖z‖ = 1 → a ≤ -σ * angularForm h d t z := by
  obtain ⟨e,σ,he,hs,hA,hd⟩ := exists_angular_maximum hne hh hhom
  let a := σ * h ((1/2 : ℝ) • e) / 2
  let W := {p : (Point n × ℝ) × Point n | a < -σ * angularForm h p.1.1 p.1.2 p.2}
  have hsub : ({(e,(0 : ℝ))} : Set (Point n × ℝ)) ×ˢ sphere (0 : Point n) 1 ⊆ interior W := by
    rintro ⟨p,z⟩ ⟨hp,hz⟩
    obtain rfl : p = (e,0) := hp
    have h₀ : a < -σ * angularForm h e 0 z :=
      angularForm_at_maximum ha hA hd (mem_sphere_zero_iff_norm.mp hz)
    exact mem_interior_iff_mem_nhds.mpr
      ((angularForm_continuous hh he z).const_mul (-σ) (lt_mem_nhds h₀))
  obtain ⟨U,V,hU,_,hu,hv,hinc⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) isOpen_interior hsub
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hu (mem_singleton _)))
  refine ⟨e,σ,a,ε,he,hs,half_pos hA,hε,?_⟩
  intro d t hd' ht z hz
  have hdt : (d,t) ∈ ball (e,(0 : ℝ)) ε := by
    rw [mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero]
    exact max_lt hd' ht
  have hW : ((d,t),z) ∈ W := interior_subset (hinc
    ⟨hball hdt,hv (mem_sphere_zero_iff_norm.mpr hz)⟩)
  exact le_of_lt hW

end EndpointFN.Profile
end
end
