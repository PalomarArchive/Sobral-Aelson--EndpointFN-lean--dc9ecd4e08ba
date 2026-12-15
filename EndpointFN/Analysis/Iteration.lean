module

public import EndpointFN.Frozen.LogWeight
public import EndpointFN.Frozen.Recurrence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A common discrete iteration for the two estimates in §6

The variable t is the logarithmic weight of a radius. The grid u starts at 1.
The forcing ratio is estimated with the weight at the *larger* radius, so the
same constant works at all intermediate scales.
-/

public section
open Set Filter
open scoped NNReal

namespace EndpointFN.Analysis

theorem one_le_logWeight {R : ℝ} (s : Ioc (0 : ℝ) R) : 1 ≤ logWeight s :=
  le_add_of_nonneg_right (Real.log_nonneg ((one_le_div s.property.1).2 s.property.2))

private theorem radius_at_weight {R t : ℝ} (hR : 0 < R) (ht : 1 ≤ t) :
    ∃ r : Ioc (0 : ℝ) R, logWeight r = t := by
  have he := Real.exp_pos (1 - t)
  have he₁ := Real.exp_le_one_iff.mpr (sub_nonpos.mpr ht)
  refine ⟨⟨R * Real.exp (1 - t), mul_pos hR he, mul_le_of_le_one_right hR.le he₁⟩, ?_⟩
  change 1 + Real.log (R / (R * Real.exp (1 - t))) = t
  rw [Real.log_div hR.ne' (mul_pos hR he).ne', Real.log_mul hR.ne' he.ne', Real.log_exp]
  ring

private theorem radius_le_iff {R : ℝ} (hR : 0 < R) (s r : Ioc (0 : ℝ) R) :
    s.val ≤ r.val ↔ logWeight r ≤ logWeight s := by
  unfold logWeight
  rw [add_le_add_iff_left, Real.log_div hR.ne' r.property.1.ne',
    Real.log_div hR.ne' s.property.1.ne', sub_le_sub_iff_left,
    Real.log_le_log_iff s.property.1 r.property.1]

private theorem forcing_identity {R : ℝ} (hR : 0 < R) (s r : Ioc (0 : ℝ) R) (η β : ℝ) :
    r.val ^ η / s.val ^ β = R ^ (η - β) *
      Real.exp (η * (1 - logWeight r) - β * (1 - logWeight s)) := by
  unfold logWeight
  rw [Real.log_div hR.ne' r.property.1.ne', Real.log_div hR.ne' s.property.1.ne',
    Real.rpow_def_of_pos r.property.1, Real.rpow_def_of_pos s.property.1,
    Real.rpow_def_of_pos hR, ← Real.exp_sub, ← Real.exp_add]
  congr 1
  ring

private theorem bracket {u : ℕ → ℝ} (hu : u 0 = 1) (htop : Tendsto u atTop atTop)
    {t : ℝ} (ht : 1 ≤ t) : ∃ k : ℕ, u k ≤ t ∧ t < u (k+1) := by
  have hex : ∃ j, t < u j := (htop.eventually (eventually_gt_atTop t)).exists
  have h := Nat.find_spec hex
  have hne : Nat.find hex ≠ 0 := fun he => by
    rw [he, hu] at h
    exact h.not_ge ht
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
  rw [hk] at h
  exact ⟨k, le_of_not_gt (Nat.find_min hex (m := k) (by rw [hk]; exact Nat.lt_succ_self k)), h⟩

/-- Allow equality only after normalization and use nonnegativity there. -/
private theorem normalized_step {R C₀ β A η : ℝ} (hC : 1 ≤ C₀) (hA : 0 ≤ A)
    {E : Ioc (0 : ℝ) R → ℝ≥0} (hE : recurrence C₀ β A η E)
    (s r : Ioc (0 : ℝ) R) (hsr : s.val ≤ r.val) :
    (E s : ℝ) / s.val ^ β ≤ C₀ * ((E r : ℝ) / r.val ^ β) + A * (r.val ^ η / s.val ^ β) := by
  have hs := Real.rpow_pos_of_pos s.property.1 β
  rcases hsr.eq_or_lt with he | lt
  · have e : s = r := Subtype.ext he
    subst s
    exact (le_mul_of_one_le_left (div_nonneg (E r).coe_nonneg hs.le) hC).trans
      (le_add_of_nonneg_right (mul_nonneg hA (div_nonneg
        (Real.rpow_nonneg r.property.1.le _) hs.le)))
  calc
    _ ≤ (C₀ * (s.val / r.val) ^ β * (E r : ℝ) + A * r.val ^ η) / s.val ^ β :=
      div_le_div_of_nonneg_right (hE s r lt) hs.le
    _ = _ := by
      rw [Real.div_rpow s.property.1.le r.property.1.le]
      have hr := Real.rpow_pos_of_pos r.property.1 β
      field_simp

/-- One estimate for every radius in the interval between two consecutive grid points. -/
private theorem grid_step {R C₀ β η A K : ℝ} (hR : 0 < R) (hC : 1 ≤ C₀)
    (hβ : 0 < β) (hA : 0 ≤ A) {E : Ioc (0 : ℝ) R → ℝ≥0}
    (hE : recurrence C₀ β A η E) (s r : Ioc (0 : ℝ) R) {t : ℝ}
    (hle : logWeight r ≤ logWeight s) (hlt : logWeight s ≤ t)
    (hf : Real.exp (η * (1 - logWeight r) - β * (1 - t)) ≤ K) :
    (E s : ℝ) / s.val ^ β ≤ C₀ * ((E r : ℝ) / r.val ^ β) + A * R ^ (η - β) * K := by
  apply (normalized_step hC hA hE s r ((radius_le_iff hR s r).mpr hle)).trans
  rw [forcing_identity hR, mul_assoc A (R ^ (η - β)) K]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ hA
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hR.le _)
  exact le_trans (Real.exp_le_exp.mpr (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hlt 1) hβ.le) _)) hf

/-- Induction at grid points. The weight of the preceding scale also controls
the normalized forcing at all scales up to the next one. -/
private theorem grid_induction {C₀ μ K T D B : ℝ}
    (hC : 0 ≤ C₀) (hK : 0 ≤ K) (hB : 1 ≤ B)
    (habs : B * μ + K ≤ B) (hT : 0 ≤ T) (hD : D ≤ T)
    (Y v : ℕ → ℝ) (hY : Y 0 ≤ T) (hv : 1 ≤ v 0) (hm : Monotone v)
    (hstep : ∀ k, C₀ * v k ≤ μ * v (k+1))
    (hrec : ∀ k, Y (k+1) ≤ C₀ * Y k + D * (K * v k)) :
    ∀ k, Y k ≤ B * T * v k := by
  have hBT := mul_nonneg (zero_le_one.trans hB) hT
  intro k
  induction k with
  | zero =>
    exact (hY.trans (le_mul_of_one_le_left hT hB)).trans
      (le_mul_of_one_le_right hBT hv)
  | succ k ih =>
    have hvk : 0 ≤ v k := zero_le_one.trans (hv.trans (hm (Nat.zero_le k)))
    have hnext : v k ≤ v (k+1) := hm (Nat.le_succ k)
    have hs := mul_le_mul_of_nonneg_left (hstep k) hBT
    have hd := mul_le_mul_of_nonneg_right hD (mul_nonneg hK hvk)
    have he := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hnext hK) hT
    calc
      _ ≤ C₀ * Y k + D * (K * v k) := hrec k
      _ ≤ C₀ * (B * T * v k) + T * (K * v (k+1)) :=
        add_le_add (mul_le_mul_of_nonneg_left ih hC) (hd.trans he)
      _ = B * T * (C₀ * v k) + T * (K * v (k+1)) := by ring
      _ ≤ B * T * (μ * v (k+1)) + T * (K * v (k+1)) := add_le_add hs le_rfl
      _ = (B * μ + K) * T * v (k+1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right habs hT)
        (hvk.trans hnext)

/-- Weighted Campanato iteration. Both the grid and weights are independent
of the initial scale, forcing size and excess. -/
theorem iterate_weighted {C₀ β η μ K : ℝ} (hC : 1 ≤ C₀) (hβ : 0 < β)
    (hμ₁ : μ < 1) (hK : 0 < K)
    (u : ℕ → ℝ) (W : ℝ → ℝ) (hu : u 0 = 1)
    (hmono : StrictMono u) (htop : Tendsto u atTop atTop)
    (hW : MonotoneOn W (Ici 1)) (hW₁ : 1 ≤ W 1)
    (hstep : ∀ k : ℕ, C₀ * W (u k) ≤ μ * W (u (k+1)))
    (hforce : ∀ k : ℕ, Real.exp (η * (1 - u k) - β * (1 - u (k+1))) ≤ K * W (u k)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R A : ℝ) (hR : 0 < R), 0 ≤ A →
      ∀ E : Ioc (0 : ℝ) R → ℝ≥0, recurrence C₀ β A η E →
      ∀ s : Ioc (0 : ℝ) R,
        (E s : ℝ) ≤ C * ((E ⟨R, hR, le_rfl⟩ : ℝ) / R ^ β + A * R ^ (η - β)) *
          s.val ^ β * W (logWeight s) := by
  let B := 1 + K / (1 - μ)
  have hden := sub_pos.mpr hμ₁
  have hB : 1 ≤ B := le_add_of_nonneg_right (div_nonneg hK.le hden.le)
  have habs : B * μ + K ≤ B := by
    have he : B * (1 - μ) = (1 - μ) + K := by
      unfold B
      rw [add_mul, one_mul, div_mul_cancel₀ K hden.ne']
    linarith only [he, hμ₁]
  have hC₀ := zero_lt_one.trans_le hC
  have hCB := mul_pos hC₀ (zero_lt_one.trans_le hB)
  refine ⟨C₀ * B + K, add_pos hCB hK, ?_⟩
  intro R A hR hA E hE s
  have hut (k : ℕ) : 1 ≤ u k := hu ▸ hmono.monotone (Nat.zero_le k)
  choose r hr using fun k => radius_at_weight hR (hut k)
  have hzero : r 0 = ⟨R, hR, le_rfl⟩ := by
    apply Subtype.ext
    apply le_antisymm (r 0).property.2
    apply (radius_le_iff hR ⟨R, hR, le_rfl⟩ (r 0)).mpr
    rw [hr, hu]
    exact one_le_logWeight _
  let D := A * R ^ (η - β)
  let Y (k : ℕ) := (E (r k) : ℝ) / (r k).val ^ β
  let T := Y 0 + D
  let v (k : ℕ) := W (u k)
  have hD : 0 ≤ D := mul_nonneg hA (Real.rpow_nonneg hR.le _)
  have hY : 0 ≤ Y 0 :=
    div_nonneg (E _).coe_nonneg (Real.rpow_nonneg (r 0).property.1.le _)
  have hT : 0 ≤ T := add_nonneg hY hD
  have hDT : D ≤ T := le_add_of_nonneg_left hY
  have hv : 1 ≤ v 0 := by unfold v; rw [hu]; exact hW₁
  have hm : Monotone v := fun i j hij => hW (hut i) (hut j) (hmono.monotone hij)
  have hgrid (k : ℕ) (z : Ioc (0 : ℝ) R)
      (hlo : u k ≤ logWeight z) (hhi : logWeight z ≤ u (k+1)) :
      (E z : ℝ) / z.val ^ β ≤ C₀ * Y k + D * (K * v k) := by
    apply grid_step hR hC hβ hA hE z (r k) _ hhi
    · rw [hr]
      exact hforce k
    · rwa [hr]
  have hrec (k : ℕ) : Y (k+1) ≤ C₀ * Y k + D * (K * v k) :=
    hgrid k (r (k+1)) (by rw [hr]; exact hmono.monotone (Nat.le_succ k)) (hr _).le
  have hb := grid_induction hC₀.le hK.le hB habs hT hDT Y v
    (le_add_of_nonneg_right hD) hv hm hstep hrec
  obtain ⟨k, hlo, hhi⟩ := bracket hu htop (one_le_logWeight s)
  have hvk : 0 ≤ v k := zero_le_one.trans (hv.trans (hm (Nat.zero_le k)))
  have hlast : (E s : ℝ) / s.val ^ β ≤ (C₀ * B + K) * T * W (logWeight s) := by
    calc
      _ ≤ C₀ * Y k + D * (K * v k) := hgrid k s hlo hhi.le
      _ ≤ C₀ * (B * T * v k) + T * (K * v k) := add_le_add
        (mul_le_mul_of_nonneg_left (hb k) hC₀.le)
        (mul_le_mul_of_nonneg_right hDT (mul_nonneg hK.le hvk))
      _ = (C₀ * B + K) * T * v k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hW (hut k) (one_le_logWeight s) hlo)
        (mul_nonneg (add_pos hCB hK).le hT)
  have hfinal := (div_le_iff₀ (Real.rpow_pos_of_pos s.property.1 β)).mp hlast
  rw [mul_right_comm _ (W (logWeight s))] at hfinal
  unfold T Y at hfinal
  rw [hzero] at hfinal
  exact hfinal

end EndpointFN.Analysis

end
