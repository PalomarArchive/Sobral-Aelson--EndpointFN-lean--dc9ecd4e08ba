module

public import EndpointFN.Frozen.Point
import EndpointFN.Foundation.ContactMinorant
import EndpointFN.Foundation.SemiconvexJet
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Peano expansion from two-sided quadratic support

On each bounded piece take one semiconvex minorant for the function and
another for its negative. Their selected slopes are opposite at contacts.
At almost every such point the two slope derivatives are opposite as well,
so their Peano expansions squeeze the original function. A countable family
of pieces suffices even when the original slope map is not measurable.
-/

public section

open Set Metric MeasureTheory Filter PLaplacian
open scoped RealInnerProductSpace Topology

namespace EndpointFN.Foundation

variable {n : ℕ} {v F : Point n → ℝ} {d : Point n → Point n} {C ρ : ℝ}

/-- A uniform two-sided quadratic bound on a set yields the expansion at
almost every point of that set, using the prescribed first derivative. -/
theorem ae_peano_on_quadratic_contact_set {E K : Set (Point n)}
    (hC : 0 ≤ C) (hK : ∀ x ∈ E, K ∈ 𝓝 x)
    (hb : ∀ x ∈ E, |v x| ≤ C ∧ ‖d x‖ ≤ C ∧ ‖x‖ ≤ C)
    (h : ∀ x ∈ E, ∀ y ∈ K, |v y - v x - ⟪d x, y - x⟫| ≤ C * ‖y - x‖ ^ 2) :
    ∀ᵐ x ∂volume, x ∈ E → ∃ A : Point n →L[ℝ] Point n,
      (∀ a b, ⟪A a, b⟫ = ⟪A b, a⟫) ∧
      ∀ ε > 0, ∀ᶠ z in 𝓝 (0 : Point n),
        |v (x + z) - v x - ⟪d x, z⟫ - (1/2 : ℝ) * ⟪A z, z⟫| ≤ ε * ‖z‖ ^ 2 := by
  rcases E.eq_empty_or_nonempty with rfl | hne
  · exact ae_of_all _ fun _ hx => (notMem_empty _ hx).elim
  obtain ⟨q, hq, hbelow, htouch⟩ := exists_semiconvex_contact_minorant hC hne hK hb h
  have hb' (x) (hx : x ∈ E) : |(-v) x| ≤ C ∧ ‖(-d) x‖ ≤ C ∧ ‖x‖ ≤ C := by
    simpa only [Pi.neg_apply, abs_neg, norm_neg] using hb x hx
  have h' (x) (hx : x ∈ E) (y) (hy : y ∈ K) :
      |(-v) y - (-v) x - ⟪(-d) x, y - x⟫| ≤ C * ‖y - x‖ ^ 2 := by
    rw [Pi.neg_apply, Pi.neg_apply, Pi.neg_apply, inner_neg_left,
      show -v y - -v x - -⟪d x, y - x⟫ = -(v y - v x - ⟪d x, y - x⟫) by ring, abs_neg]
    exact h x hx y hy
  obtain ⟨q', hq', hbelow', htouch'⟩ := exists_semiconvex_contact_minorant hC hne hK hb' h'
  let P := fun x => subgradSel q x - (2 * C) • x
  let Q := fun x => subgradSel q' x - (2 * C) • x
  have hj := ae_semiconvex_jet hq C
  have hj' := ae_semiconvex_jet hq' C
  have hd : ∀ᵐ x ∂volume, DifferentiableAt ℝ (P + Q) x := by
    filter_upwards [hj, hj'] with x hu hw
    obtain ⟨A, hA, _⟩ := hu
    obtain ⟨B, hB, _⟩ := hw
    exact (hA.add hB).differentiableAt
  filter_upwards [hj, hj', ae_fderiv_zero_on_zero_set hd] with x hu hw hzero
  intro hx
  obtain ⟨A, hA, hsym, ha⟩ := hu
  obtain ⟨B, hB, _, hbjet⟩ := hw
  obtain ⟨he, hp⟩ := htouch x hx
  obtain ⟨he', hp'⟩ := htouch' x hx
  have hsum : (P + Q) x = 0 := by
    simp only [Pi.add_apply, P, Q, hp, hp', Pi.neg_apply, add_neg_cancel]
  have hAB : A + B = 0 := (hA.add hB).fderiv.symm.trans (hzero hsum)
  have hneg : B = -A := add_eq_zero_iff_eq_neg'.mp hAB
  refine ⟨A, hsym, ?_⟩
  intro ε hε
  have ht : Tendsto (fun z : Point n => x + z) (𝓝 0) (𝓝 x) := by
    have hh : Continuous (fun z : Point n => x + z) := continuous_const.add continuous_id
    simpa only [add_zero] using hh.tendsto 0
  filter_upwards [ht.eventually (ha ε hε), ht.eventually (hbjet ε hε), ht.eventually (hK x hx)]
    with z hz hz' hmem
  simp only [add_sub_cancel_left, he, hp] at hz
  simp only [add_sub_cancel_left, he', hp', Pi.neg_apply, inner_neg_left, hneg,
    neg_apply] at hz'
  have hvl := hbelow (x + z) hmem
  have hvu := hbelow' (x + z) hmem
  rw [Pi.neg_apply] at hvu
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hz).1, hvl],
    by linarith only [(abs_le.mp hz').1, hvu]⟩

/-- Extend a local quadratic remainder to the double ball at a single point.
Only finiteness of the local constant is used. -/
private theorem exists_global_quadratic_coefficient {x : Point n}
    (hv : ContinuousOn v (closedBall 0 2)) (hρ : 0 < ρ) (hx : x ∈ ball 0 1)
    (h : ‖d x‖ ≤ F x ∧ ∀ z : Point n, ‖z‖ < ρ →
      |v (x + z) - v x - ⟪d x, z⟫| ≤ F x * ‖z‖ ^ 2) :
    ∃ m : ℕ, (|v x| ≤ m ∧ ‖d x‖ ≤ m ∧ ‖x‖ ≤ m) ∧
      ∀ y ∈ closedBall 0 2, |v y - v x - ⟪d x, y - x⟫| ≤ m * ‖y - x‖ ^ 2 := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hv
  have hx1 : ‖x‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hx
  have hx2 : x ∈ closedBall 0 2 :=
    ball_subset_closedBall (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2) hx)
  have hxv : |v x| ≤ M := by simpa only [Real.norm_eq_abs] using hM x hx2
  obtain ⟨m, hm⟩ := exists_nat_ge (max (max M (F x)) (max 1 ((2 * M + 3 * F x) / ρ ^ 2)))
  obtain ⟨hM', hF⟩ := max_le_iff.mp (max_le_iff.mp hm).1
  obtain ⟨h1, hfar⟩ := max_le_iff.mp (max_le_iff.mp hm).2
  refine ⟨m, ⟨hxv.trans hM', h.1.trans hF, hx1.le.trans h1⟩, ?_⟩
  intro y hy
  rcases lt_or_ge ‖y - x‖ ρ with hdist | hdist
  · have hl := h.2 (y - x) hdist
    rw [add_sub_cancel] at hl
    exact hl.trans (mul_le_mul_of_nonneg_right hF (sq_nonneg _))
  have hyv : |v y| ≤ M := by simpa only [Real.norm_eq_abs] using hM y hy
  have hy2 : ‖y‖ ≤ 2 := by simpa only [mem_closedBall, dist_zero_right] using hy
  have hdist' : ‖y - x‖ ≤ 3 := by linarith only [norm_sub_le y x, hy2, hx1]
  have hi : |⟪d x, y - x⟫| ≤ F x * 3 := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul h.1 hdist' (norm_nonneg _) ((norm_nonneg _).trans h.1))
  have hlo := (div_le_iff₀ (sq_pos_of_pos hρ)).mp hfar
  have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.le hdist 2) (Nat.cast_nonneg m)
  rw [abs_le] at hxv hyv hi ⊢
  constructor <;> linarith only [hxv.1, hxv.2, hyv.1, hyv.2, hi.1, hi.2, hlo, hsq]

/-- A two-sided quadratic remainder with a finite pointwise coefficient gives
a symmetric Peano Hessian almost everywhere on the unit ball. -/
theorem exists_ae_peano_of_quadratic_contacts (hv : ContinuousOn v (closedBall 0 2))
    (hρ : 0 < ρ)
    (h : ∀ᵐ x ∂volume.restrict (ball (0 : Point n) 1), ‖d x‖ ≤ F x ∧
      ∀ z : Point n, ‖z‖ < ρ → |v (x + z) - v x - ⟪d x, z⟫| ≤ F x * ‖z‖ ^ 2) :
    ∃ A : Point n → Point n →L[ℝ] Point n, (∀ x a b, ⟪A x a, b⟫ = ⟪A x b, a⟫) ∧
      ∀ᵐ x ∂volume.restrict (ball (0 : Point n) 1), ∀ ε > 0,
        ∀ᶠ z in 𝓝 (0 : Point n),
          |v (x + z) - v x - ⟪d x, z⟫ - (1/2 : ℝ) * ⟪A x z, z⟫| ≤ ε * ‖z‖ ^ 2 := by
  classical
  let K := closedBall (0 : Point n) 2
  let E := fun m : ℕ => {x : Point n | x ∈ ball 0 1 ∧
    (|v x| ≤ m ∧ ‖d x‖ ≤ m ∧ ‖x‖ ≤ m) ∧
    ∀ y ∈ K, |v y - v x - ⟪d x, y - x⟫| ≤ m * ‖y - x‖ ^ 2}
  have hK (m) (x) (hx : x ∈ E m) : K ∈ 𝓝 x :=
    closedBall_mem_nhds_of_mem (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2) hx.1)
  let J := fun x (B : Point n →L[ℝ] Point n) =>
    (∀ a b, ⟪B a, b⟫ = ⟪B b, a⟫) ∧ ∀ ε > 0, ∀ᶠ z in 𝓝 (0 : Point n),
      |v (x + z) - v x - ⟪d x, z⟫ - (1/2 : ℝ) * ⟪B z, z⟫| ≤ ε * ‖z‖ ^ 2
  have hpieces : ∀ᵐ x ∂volume, ∀ m : ℕ, x ∈ E m → ∃ B, J x B :=
    ae_all_iff.mpr fun m => ae_peano_on_quadratic_contact_set (Nat.cast_nonneg m)
      (hK m) (fun _ hx => hx.2.1) (fun _ hx => hx.2.2)
  have hj : ∀ᵐ x ∂volume.restrict (ball (0 : Point n) 1), ∃ B, J x B := by
    filter_upwards [h, ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hpieces] with x hx hxU hp
    obtain ⟨m, hm⟩ := exists_global_quadratic_coefficient hv hρ hxU hx
    exact hp m ⟨hxU, hm⟩
  let A := fun x => if hjx : ∃ B, J x B then Classical.choose hjx else 0
  have hA (x) (hx : ∃ B, J x B) : J x (A x) := by
    unfold A
    rw [dite_eq_left hx]
    exact Classical.choose_spec hx
  refine ⟨A, ?_, hj.mono fun x hx => (hA x hx).2⟩
  intro x
  by_cases hx : ∃ B, J x B
  · exact (hA x hx).1
  · intro a b
    simp only [A, dite_eq_right hx, zero_apply, inner_zero_left]

end EndpointFN.Foundation

end
