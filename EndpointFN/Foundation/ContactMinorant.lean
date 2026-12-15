module

public import EndpointFN.Foundation.Subgrad
public import EndpointFN.Frozen.Point
public import Mathlib.Analysis.Convex.Function
import EndpointFN.Foundation.ContactSet
import EndpointFN.Foundation.SemiconvexJet
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Semiconvex minorants on a set of quadratic contacts

The supremum of the lower supporting paraboloids becomes convex after a
quadratic is added. Each selected subgradient, with the quadratic removed,
agrees with the prescribed slope at every contact. A density consequence of
the Jacobian theory identifies derivatives where two such slopes agree.
-/

public section

open Set Metric MeasureTheory Filter PLaplacian
open scoped RealInnerProductSpace Topology NNReal

namespace EndpointFN.Foundation

variable {n : ℕ} {K E : Set (Point n)} {v : Point n → ℝ} {d : Point n → Point n} {C : ℝ}

/-- At almost every zero of an almost everywhere differentiable map its
derivative vanishes. Cut out a measurable null set before applying the
linear approximation estimate with both map and tolerance zero. -/
theorem ae_fderiv_zero_on_zero_set {P : Point n → Point n}
    (hd : ∀ᵐ x ∂volume, DifferentiableAt ℝ P x) :
    ∀ᵐ x ∂volume, P x = 0 → fderiv ℝ P x = 0 := by
  obtain ⟨N, hN, hm, hn⟩ := exists_measurable_superset_of_null (ae_iff.mp hd)
  have hdiff (x) (hx : x ∈ Nᶜ) : DifferentiableAt ℝ P x :=
    not_not.mp (fun h => hx (hN h))
  have hc : ContinuousOn P Nᶜ := fun x hx => (hdiff x hx).continuousAt.continuousWithinAt
  let S := P ⁻¹' {0} ∩ Nᶜ
  have hS : MeasurableSet S := by
    obtain ⟨T, hT, he⟩ := continuousOn_iff_isClosed.mp hc {0} isClosed_singleton
    unfold S
    rw [he]
    exact hT.measurableSet.inter hm.compl
  have hlin : ApproximatesLinearOn P (0 : Point n →L[ℝ] Point n) S 0 := by
    intro x hx y hy
    have hx' : P x = 0 := hx.1
    have hy' : P y = 0 := hy.1
    simp only [hx', hy', sub_zero, zero_apply, norm_zero, NNReal.coe_zero, zero_mul, le_refl]
  have ha := hlin.norm_fderiv_sub_le volume hS (fderiv ℝ P)
    (fun x hx => (hdiff x hx.2).hasFDerivAt.hasFDerivWithinAt)
  have hgood : ∀ᵐ x ∂volume, x ∉ N := by simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hn
  filter_upwards [hgood, (ae_restrict_iff' hS).mp ha] with x hx h
  intro he
  have ht := h ⟨he, hx⟩
  rw [sub_zero] at ht
  exact nnnorm_eq_zero.mp (le_antisymm ht (by positivity))

/-- Construct a convex function q such that q minus the quadratic lies below
v on K and agrees with v and its slope on E. No regularity of E is required. -/
theorem exists_semiconvex_contact_minorant (hC : 0 ≤ C) (hne : E.Nonempty)
    (hK : ∀ x ∈ E, K ∈ 𝓝 x)
    (hb : ∀ x ∈ E, |v x| ≤ C ∧ ‖d x‖ ≤ C ∧ ‖x‖ ≤ C)
    (h : ∀ x ∈ E, ∀ y ∈ K, |v y - v x - ⟪d x, y - x⟫| ≤ C * ‖y - x‖ ^ 2) :
    ∃ q : Point n → ℝ, ConvexOn ℝ univ q ∧
      (∀ y ∈ K, q y - C * ‖y‖ ^ 2 ≤ v y) ∧
      ∀ x ∈ E, q x - C * ‖x‖ ^ 2 = v x ∧ subgradSel q x - (2 * C) • x = d x := by
  let p := fun y x => v x + ⟪d x, y - x⟫ - C * ‖y - x‖ ^ 2 + C * ‖y‖ ^ 2
  let q := fun y => sSup (Set.image (p y) E)
  have hbd (y) : BddAbove (Set.image (p y) E) := by
    refine ⟨C + C * (‖y‖ + C) + C * ‖y‖ ^ 2, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hv, hd, hx'⟩ := hb x hx
    have hdist := (norm_sub_le y x).trans (add_le_add_right hx' _)
    have hi := (le_abs_self _).trans ((abs_real_inner_le_norm (d x) (y - x)).trans
      (mul_le_mul hd hdist (norm_nonneg _) hC))
    change p y x ≤ _
    unfold p
    linarith only [(abs_le.mp hv).2, hi, mul_nonneg hC (sq_nonneg ‖y - x‖)]
  have hle (y) (x) (hx : x ∈ E) : p y x ≤ q y :=
    le_csSup (hbd y) (mem_image_of_mem (p y) hx)
  have hform (y x) : p y x =
      v x - ⟪d x, x⟫ - C * ‖x‖ ^ 2 + ⟪d x + (2 * C) • x, y⟫ := by
    unfold p
    rw [norm_sub_sq_real, inner_sub_right, inner_add_left, real_inner_smul_left,
      real_inner_comm y x]
    ring
  have hq : ConvexOn ℝ univ q := by
    refine ⟨convex_univ, ?_⟩
    intro y _ z _ a b ha hb' hab
    apply csSup_le (hne.image (p (a • y + b • z)))
    rintro _ ⟨x, hx, rfl⟩
    simp only [smul_eq_mul]
    calc
      p (a • y + b • z) x = a * p y x + b * p z x := by
        rw [hform, hform, hform, inner_add_right, real_inner_smul_right,
          real_inner_smul_right, show b = 1 - a by linarith only [hab]]
        ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hle y x hx) ha)
        (mul_le_mul_of_nonneg_left (hle z x hx) hb')
  have hbelow (y) (hy : y ∈ K) : q y - C * ‖y‖ ^ 2 ≤ v y := by
    apply sub_le_iff_le_add.mpr
    apply csSup_le (hne.image (p y))
    rintro _ ⟨x, hx, rfl⟩
    unfold p
    linarith only [(abs_le.mp (h x hx y hy)).1]
  refine ⟨q, hq, hbelow, ?_⟩
  intro x hx
  have he : q x - C * ‖x‖ ^ 2 = v x := by
    refine le_antisymm (hbelow x (mem_of_mem_nhds (hK x hx))) ?_
    have hl := hle x x hx
    simp only [p, sub_self, inner_zero_right, add_zero, norm_zero,
      zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, sub_zero] at hl
    exact le_sub_iff_add_le.mpr hl
  refine ⟨he, ?_⟩
  apply eq_of_lower_quadratic_upper_affine (W := fun y => v y - C * ‖y - x‖ ^ 2)
    (A := 2 * C) (by positivity) (hK x hx)
  · intro y hy
    simp only [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, sub_zero]
    linarith only [he, semiconvex_lower_support hq C x y, hbelow y hy]
  · intro y hy
    simp only [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, sub_zero]
    linarith only [(abs_le.mp (h x hx y hy)).2]

end EndpointFN.Foundation

end
