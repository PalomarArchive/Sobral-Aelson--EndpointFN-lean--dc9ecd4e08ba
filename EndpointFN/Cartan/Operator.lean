module

public import EndpointFN.Cartan.PucciExtension
public import EndpointFN.Cartan.DirectionalBound
public import EndpointFN.Cartan.TraceControl

/-! # A positively homogeneous elliptic operator for a separated Hessian family

A positive direction for each directed difference controls its adverse trace
by choosing the upper ellipticity constant once for the entire cone.
The Pucci infimum extension then vanishes on each ray through a unit
Hessian. A scaling law transfers the equation to every nonzero point.
-/

public section

open EndpointFN Metric
open scoped NNReal

namespace EndpointFN.Cartan

variable {n : ℕ} {H : Point n → Sym n}

/-- Realize the Hessians on the unit sphere as zeros of one uniformly elliptic
operator, assuming quantitative positive directions for all ray differences. -/
theorem exists_elliptic_on_sphere (hn : 2 ≤ n)
    (htrace : ∃ K : ℝ≥0, LipschitzOnWith K (fun x : Point n => (H x).val.trace) (sphere 0 1))
    (hsep : ∃ c : ℝ, 0 < c ∧ ∀ u v : Point n, ‖u‖ = 1 → ‖v‖ = 1 →
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      ∃ z : Point n, ‖z‖ = 1 ∧
        c * ‖a • u - b • v‖ ≤ z.ofLp ⬝ᵥ (a • H u - b • H v).val.mulVec z.ofLp) :
    ∃ L : ℝ, 1 ≤ L ∧ ∃ F : Sym n → ℝ, elliptic 1 L F ∧
      (∀ (t : ℝ) (X : Sym n), 0 < t → F (t • X) = t * F X) ∧
      ∀ x : Point n, ‖x‖ = 1 → F (H x) = 0 := by
  obtain ⟨c, hc, hsep⟩ := hsep
  obtain ⟨B, hB, htr⟩ := exists_trace_bound htrace
  let L := 1 + B / c
  have hL : 1 ≤ L := le_add_of_nonneg_right (div_nonneg hB hc.le)
  have hLc : (L - 1) * c = B := by
    rw [show L - 1 = B / c by unfold L; exact add_sub_cancel_left _ _, div_mul_cancel₀ _ hc.ne']
  let S := {X : Sym n | ∃ u : Point n, ‖u‖ = 1 ∧ ∃ a : ℝ, 0 ≤ a ∧ X = a • H u}
  have hz : 0 ∈ S := by
    refine ⟨EuclideanSpace.single (⟨0, by omega⟩ : Fin n) 1, ?_, 0, le_rfl, (zero_smul _ _).symm⟩
    simp
  have hscale (t : ℝ) (ht : 0 < t) : ∀ A ∈ S, t • A ∈ S := by
    rintro _ ⟨u, hu, a, ha, rfl⟩
    exact ⟨u, hu, t * a, mul_nonneg ht.le ha, (mul_smul _ _ _).symm⟩
  have hcone : ∀ X ∈ S, ∀ Y ∈ S, 0 ≤ pucci L 1 (X - Y) := by
    rintro _ ⟨u, hu, a, ha, rfl⟩ _ ⟨v, hv, b, hb, rfl⟩
    obtain ⟨z, hz, hdir⟩ := hsep u v hu hv a b ha hb
    have htrace' := (abs_le.mp (htr u v hu hv a b ha hb)).1
    have hpos := mul_le_mul_of_nonneg_left hdir (sub_nonneg.mpr hL)
    rw [← mul_assoc, hLc] at hpos
    refine le_trans ?_ (trace_add_direction_le_pucci _ hz hL)
    exact neg_le_iff_add_nonneg.mp ((neg_le_neg hpos).trans htrace')
  obtain ⟨F, hF, hhom, hS⟩ := exists_elliptic_extension hL hz hscale hcone
  exact ⟨L, hL, F, hF, hhom, fun x hx => hS _ ⟨x, hx, 1, zero_le_one, (one_smul _ _).symm⟩⟩

/-- A homogeneous Hessian satisfies the equation off the origin. No restriction
on its degree is needed for this last scaling argument. -/
theorem exists_elliptic_for_hessian {α : ℝ} (hn : 2 ≤ n)
    (htrace : ∃ K : ℝ≥0, LipschitzOnWith K (fun x : Point n => (H x).val.trace) (sphere 0 1))
    (hsep : ∃ c : ℝ, 0 < c ∧ ∀ u v : Point n, ‖u‖ = 1 → ‖v‖ = 1 →
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      ∃ z : Point n, ‖z‖ = 1 ∧
        c * ‖a • u - b • v‖ ≤ z.ofLp ⬝ᵥ (a • H u - b • H v).val.mulVec z.ofLp)
    (hhom : ∀ (t : ℝ) (x : Point n), 0 < t → x ≠ 0 → H (t • x) = t ^ (α - 1) • H x) :
    ∃ L : ℝ, 1 ≤ L ∧ ∃ F : Sym n → ℝ, elliptic 1 L F ∧
      (∀ (t : ℝ) (X : Sym n), 0 < t → F (t • X) = t * F X) ∧
      ∀ x : Point n, x ≠ 0 → F (H x) = 0 := by
  obtain ⟨L, hL, F, hF, ht, hunit⟩ := exists_elliptic_on_sphere hn htrace hsep
  refine ⟨L, hL, F, hF, ht, ?_⟩
  intro x hx
  have hr := inv_pos.mpr (norm_pos_iff.mpr hx)
  have h : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hz := hunit _ h
  rw [hhom _ _ hr hx, ht _ _ (Real.rpow_pos_of_pos hr _)] at hz
  exact (mul_eq_zero.mp hz).resolve_left (Real.rpow_pos_of_pos hr _).ne'

end EndpointFN.Cartan

end
