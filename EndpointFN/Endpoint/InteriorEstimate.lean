module

public import EndpointFN.Endpoint.InteriorExpansion
public import EndpointFN.Endpoint.InteriorGeometry
public import EndpointFN.Frozen.InFamily
public import EndpointFN.Frozen.LpSolution
import EndpointFN.Foundation.Viscosity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Interior estimates from a family of pointwise Taylor bounds

The constants are chosen before the domain and the compactly contained set.
The diameter enters only through the weight. All estimates first use the
norms on the union of interior balls, where both norms are finite.
-/

public section

open Set Metric MeasureTheory
open scoped ENNReal

namespace EndpointFN.Endpoint

open EndpointFN.Foundation

variable {n : ℕ} {l L p α σ C E R D : ℝ} {P : ℝ → ℝ → ℝ} {W K : Set (Point n)}
  {u f : Point n → ℝ}

/-- Compare the two expansions using a running maximum on the diameter interval. -/
private theorem interior_pair_bound
    (hC : 0 < C) (hR : 0 < R) (hRD : R ≤ D)
    (hP : ∀ d ∈ Ioc 0 R, 1 ≤ P R d ∧ P R d ≤ P D d)
    {w : ℝ → ℝ}
    (hw : MonotoneOn w (Icc 0 D))
    (hcomp : ∀ d ∈ Icc 0 D, d ^ α * P D d ≤ w d ∧ w d ≤ E * (d ^ α * P D d))
    (hu : MemLp u ⊤ (volume.restrict W))
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict W))
    (hsub : ∀ y ∈ K, ball y R ⊆ W)
    (h : ∀ y ∈ K, ∃ b : Point n, HasGradientAt u b y ∧ affineError u y b y = 0 ∧
      ∀ t ∈ ball y R, t ≠ y →
        let d := dist t y
        let θ := excess (ball y R) u / ENNReal.ofReal (R ^ (1 + α)) +
          ENNReal.ofReal (R ^ σ) * eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball y R))
        ENNReal.ofReal (affineError u y b t) ≤ ENNReal.ofReal (C * d ^ (1 + α) * P R d) * θ)
    {x z : Point n} (hx : x ∈ K) (hz : z ∈ K) (hd : 0 < dist x z) (hdD : dist x z ≤ D) :
    edist (gradient u x) (gradient u z) ≤
      ENNReal.ofReal (8 * ((C + 1) * (1 / R ^ (1 + α) + R ^ σ)) * E *
        dist x z ^ α * P D (dist x z)) *
        (eLpNorm u ⊤ (volume.restrict W) + eLpNorm f (ENNReal.ofReal p) (volume.restrict W)) := by
  let N := (eLpNorm u ⊤ (volume.restrict W) +
    eLpNorm f (ENNReal.ofReal p) (volume.restrict W)).toReal
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have he : ENNReal.ofReal N = _ :=
    ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨hu.eLpNorm_ne_top, hf.eLpNorm_ne_top⟩)
  have huN : eLpNorm u ⊤ (volume.restrict W) ≤ ENNReal.ofReal N :=
    (le_add_of_nonneg_right bot_le).trans_eq he.symm
  have hfN : eLpNorm f (ENNReal.ofReal p) (volume.restrict W) ≤ ENNReal.ofReal N :=
    (le_add_of_nonneg_left bot_le).trans_eq he.symm
  let B := 1 / R ^ (1 + α) + R ^ σ
  let M := (C + 1) * B
  have hB : 0 < B := by unfold B; positivity
  have hM : 1 / R ^ (1 + α) ≤ M :=
    (le_add_of_nonneg_right (Real.rpow_nonneg hR.le σ)).trans
      (le_mul_of_one_le_left hB.le (le_add_of_nonneg_left hC.le))
  have hPw (d) (hd : d ∈ Ioc 0 R) : d ^ α * P R d ≤ w d :=
    (mul_le_mul_of_nonneg_left (hP d hd).2 (Real.rpow_nonneg hd.1.le _)).trans
      (hcomp d ⟨hd.1.le, hd.2.trans hRD⟩).1
  have hlower (d) (hd : d ∈ Ioc 0 R) : d ^ α ≤ w d :=
    (le_mul_of_one_le_right (Real.rpow_nonneg hd.1.le _) (hP d hd).1).trans (hPw d hd)
  have hwr : R ^ α ≤ w R := hlower R ⟨hR, le_rfl⟩
  have hw₀ (d) (hd : d ∈ Ioc 0 D) : 0 ≤ w d := by
    rcases le_or_gt d R with hle | hlt
    · exact (Real.rpow_nonneg hd.1.le α).trans (hlower d ⟨hd.1, hle⟩)
    exact ((Real.rpow_nonneg hR.le α).trans hwr).trans
      (hw ⟨hR.le, hRD⟩ ⟨hd.1.le, hd.2⟩ hlt.le)
  have hex (y) (hy : y ∈ K) : expands_at u w R (M * N) y (gradient u y) := by
    obtain ⟨b, hb, _, ht⟩ := h y hy
    rw [hb.gradient]
    have hθ := interior_taylor_coefficient_le (α := α) (σ := σ) hR hN (hsub y hy) huN hfN
    apply expands_at_of_interior_taylor hRD hw hw₀ hPw hC.le (mul_nonneg hB.le hN) _ hθ ht
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hB.le) hN
  have hut := (ENNReal.toReal_mono ENNReal.ofReal_ne_top huN).trans_eq
    (ENNReal.toReal_ofReal hN)
  have hle := norm_sub_gradient_le_of_interior_expansions hR hRD hN hM hw hwr
    hu hut (hsub x hx) (hsub z hz) (hex x hx) (hex z hz) hd hdD
  rw [edist_dist, dist_eq_norm (gradient u x), ← he, ← ENNReal.ofReal_mul' hN]
  apply ENNReal.ofReal_le_ofReal
  have hM₀ : 0 < M := by unfold M; positivity
  exact (hle.trans (mul_le_mul_of_nonneg_left (hcomp _ ⟨hd.le, hdD⟩).2
    (by positivity))).trans_eq (by unfold M B; ring)

/-- Uniform interior bounds with the finite norms on the actual union of balls.
The source exponent σ is zero in the critical case. -/
theorem local_gradient_of_pointwise
    (hP : ∀ R D d : ℝ, 0 < d → d ≤ R → R ≤ D → 1 ≤ P R d ∧ P R d ≤ P D d)
    (henv : ∃ E : ℝ, 1 ≤ E ∧ ∀ D : ℝ, 0 < D →
      ∃ w : ℝ → ℝ, MonotoneOn w (Icc 0 D) ∧
        ∀ d ∈ Icc 0 D, d ^ α * P D d ≤ w d ∧ w d ≤ E * (d ^ α * P D d))
    (hpt : ∃ C : ℝ, 0 < C ∧
      ∀ F : Sym n → ℝ, in_family l L F →
      ∀ (x₀ : Point n) (R : ℝ), 0 < R → ∀ u f : Point n → ℝ,
        ContinuousOn u (closedBall x₀ R) →
        MemLp f (ENNReal.ofReal p) (volume.restrict (ball x₀ R)) →
        lp_solution p F (ball x₀ R) u f →
        ∃ b : Point n, HasGradientAt u b x₀ ∧ affineError u x₀ b x₀ = 0 ∧
          ∀ x ∈ ball x₀ R, x ≠ x₀ →
            let d := dist x x₀
            let θ := excess (ball x₀ R) u / ENNReal.ofReal (R ^ (1 + α)) +
              ENNReal.ofReal (R ^ σ) * eLpNorm f (ENNReal.ofReal p) (volume.restrict (ball x₀ R))
            ENNReal.ofReal (affineError u x₀ b x) ≤
              ENNReal.ofReal (C * d ^ (1 + α) * P R d) * θ) :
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
            edist (gradient u x) (gradient u z) ≤ ENNReal.ofReal (C ρ⁻¹ * d ^ α * P D d) *
              (eLpNorm u ⊤ (volume.restrict W) + eLpNorm f (ENNReal.ofReal p) (volume.restrict W)) := by
  obtain ⟨E, hE, henv⟩ := henv
  obtain ⟨C, hC, hpt⟩ := hpt
  refine ⟨fun t => 8 * ((C + 1) * (1 / t⁻¹ ^ (1 + α) + t⁻¹ ^ σ)) * E, ?_, ?_⟩
  · intro t ht
    have hE₀ := zero_lt_one.trans_le hE
    positivity
  intro F hF U hU u f hf hu
  have hl (y : Point n) (r : ℝ) (hr : 0 < r) (hs : closedBall y r ⊆ U) :=
    hpt F hF y r hr u f (hu.2.2.1.mono hs)
      (hf.mono_measure (Measure.restrict_mono_set _ (ball_subset_closedBall.trans hs)))
      (restrict_lp_solution hu isOpen_ball (ball_subset_closedBall.trans hs))
  constructor
  · intro y hy
    obtain ⟨r, hr, hs⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hy)
    obtain ⟨_, hb, _⟩ := hl y r hr hs
    exact hb.differentiableAt
  intro K hK ρ D W
  have hρ : 0 < ρ := interiorRadius_pos hU hK
  have hρD : ρ ≤ D := by
    unfold D
    linarith only [hρ, Metric.diam_nonneg (s := K)]
  have hW : inside W U := inside_interior_balls hU hK
  have hsub : W ⊆ U := subset_closure.trans hW.2
  have huW := memLp_top_inside hu.2.2.1 (isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
    isOpen_ball) hW
  have hfW := hf.mono_measure (Measure.restrict_mono_set _ hsub)
  refine ⟨huW.eLpNorm_lt_top, hfW.eLpNorm_lt_top, ?_⟩
  intro x hx z hz hne d
  obtain ⟨w, hw, hcomp⟩ := henv D (hρ.trans_le hρD)
  have hs (y) (hy : y ∈ K) : closedBall y ρ ⊆ W :=
    (closedBall_subset_ball (by linarith only [hρ] : ρ < 2 * ρ)).trans
      (subset_iUnion₂ (s := fun y (_ : y ∈ K) => ball y (2 * ρ)) y hy)
  have hdD : d ≤ D :=
    (dist_le_diam_of_mem (hK.1.isBounded.subset subset_closure) hx hz).trans
      (le_add_of_nonneg_right (by positivity))
  simp only [inv_inv]
  exact interior_pair_bound (P := P) hC hρ hρD (fun d hd => hP _ _ d hd.1 hd.2 hρD)
    hw hcomp huW hfW (fun y hy => ball_subset_closedBall.trans (hs y hy))
    (fun y hy => hl y ρ hρ ((hs y hy).trans hsub)) hx hz (dist_pos.mpr hne) hdD

end EndpointFN.Endpoint

end
