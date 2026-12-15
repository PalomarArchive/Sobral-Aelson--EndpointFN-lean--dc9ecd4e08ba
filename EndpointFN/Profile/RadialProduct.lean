module

public import EndpointFN.Profile.ProfileScaling
public import EndpointFN.Profile.RadialBound
public import EndpointFN.Frozen.ClassicalSource
import EndpointFN.Foundation.Hessian
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The radial product estimate of Proposition 7.1

The profile is smooth and solves the equation only on the punctured ball.
Positive homogeneity cancels the multiple of its Hessian, including the
zero multiplier by normalization. Ellipticity controls the remainder in
the Frobenius norm.
-/

public section

open Set Metric
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

namespace EndpointFN.Profile

variable {n : ℕ} {l L α : ℝ} {F : Sym n → ℝ} {h : Point n → ℝ} {x : Point n}

/-- Homogeneity at factor two forces the value at zero to vanish. -/
theorem cancel_nonneg_smul (hpos : ∀ (t : ℝ) (X : Sym n), 0 < t → F (t • X) = t * F X)
    {t : ℝ} {H : Sym n} (ht : 0 ≤ t) (hH : F H = 0) : F (t • H) = 0 := by
  rcases ht.eq_or_lt with he | hp
  · rw [← he, zero_smul]
    have h₀ := hpos 2 0 (by norm_num)
    rw [smul_zero] at h₀
    linarith only [h₀]
  rw [hpos t H hp, hH, mul_zero]

/-- Classical second derivatives exist at every admissible radius. -/
theorem exists_radial_product_hessian (hh : ContDiffOn ℝ ∞ h (ball 0 1 \ {0}))
    (hx : x ∈ ball 0 1 \ {0}) {φ : ℝ → ℝ} (hφ : ContDiffAt ℝ 2 φ ‖x‖) :
    ∃ K : Sym n, has_hessian (fun y => h y * φ ‖y‖) x K := by
  have hv : IsOpen (ball (0 : Point n) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hc : ContDiffAt ℝ 2 h x := (hh.contDiffAt (hv.mem_nhds hx)).of_le (by simp)
  have hr : ContDiffAt ℝ 2 (fun y : Point n => ‖y‖) x := contDiffAt_id.norm ℝ hx.2
  exact Foundation.exists_has_hessian (hc.mul (hφ.comp x hr))

/-- General radial estimate, with a constant independent of the multiplier.
The bound holds throughout the punctured unit ball. -/
theorem radial_product_estimate (hn : 2 ≤ n) (hl : 0 < l) (hlL : l ≤ L)
    (hF : elliptic l L F)
    (hpos : ∀ (t : ℝ) (X : Sym n), 0 < t → F (t • X) = t * F X)
    (hh : ContDiffOn ℝ ∞ h (ball 0 1 \ {0}))
    (heq : classical_source F (ball 0 1 \ {0}) h (fun _ => 0))
    (hhom : ∀ (t : ℝ) (x : Point n), 0 < t → x ∈ ball 0 1 \ {0} →
      t • x ∈ ball 0 1 \ {0} → h (t • x) = t ^ (1 + α) * h x) :
    ∀ φ : ℝ → ℝ, ContDiffOn ℝ 2 φ (Ioo (0 : ℝ) 1) →
      (∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ φ r) →
      ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ x ∈ ball (0 : Point n) 1 \ {0}, ‖x‖ < δ →
        ∃ H : Sym n, has_hessian (fun y => h y * φ ‖y‖) x H ∧
          |F H| ≤ C * (‖x‖ ^ α * |deriv φ ‖x‖| +
            ‖x‖ ^ (1 + α) * |deriv (deriv φ) ‖x‖|) := by
  obtain ⟨C, hC, hb⟩ := profile_scaling hh hhom
  have hL := hl.trans_le hlL
  have hn₀ : 0 < n := by omega
  intro φ hφ hφ₀
  refine ⟨L * n * (n * (4*C)), 1, by positivity, one_pos, ?_⟩
  intro y hy hyr
  have hr : ‖y‖ ∈ Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.mpr hy.2, hyr⟩
  have hc := hφ.contDiffAt (isOpen_Ioo.mem_nhds hr)
  obtain ⟨H, hH, hzero⟩ := heq.2 y hy
  obtain ⟨K, hK⟩ := exists_radial_product_hessian hh hy hc
  have hcancel := cancel_nonneg_smul hpos (hφ₀ _ hr) hzero.symm
  have hsub := Foundation.elliptic_abs_sub_le_mul_frobenius hF hl.le hL.le K (φ ‖y‖ • H)
  rw [hcancel, sub_zero] at hsub
  obtain ⟨hv, hd, _⟩ := hb y hy
  have herr := radial_product_frobenius hy.2 hc hH hK hC hv hd
  refine ⟨K, hK, hsub.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left herr (show 0 ≤ L * (n : ℝ) by positivity)).trans_eq (by ring)

end EndpointFN.Profile

end
