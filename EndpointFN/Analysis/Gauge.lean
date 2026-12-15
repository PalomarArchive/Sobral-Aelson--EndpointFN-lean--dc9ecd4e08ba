module

public import EndpointFN.Frozen.LogWeight
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Uniform estimates for the two weights in Sections 4 and 5

A comparison at exponent `a / 2` leaves geometric decay in the dyadic series
at both `a` and `1 + a`. All constants are independent of the outer radius.
-/

public section

open Set Filter
open scoped Topology

namespace EndpointFN.Analysis

private theorem log_weight_regular {R : ℝ} (hR : 0 < R) :
    ContinuousOn (fun s => 1 + Real.log (R / s)) (Ioc 0 R) ∧
    (∀ s ∈ Ioc 0 R, 1 ≤ 1 + Real.log (R / s)) ∧
    AntitoneOn (fun s => 1 + Real.log (R / s)) (Ioc 0 R) := by
  refine ⟨continuousOn_const.add ?_, ?_, ?_⟩
  · exact (continuousOn_const.div continuousOn_id (fun _ hs => hs.1.ne')).log
      (fun _ hs => (div_pos hR hs.1).ne')
  · intro s hs
    show 1 ≤ logWeight (R := R) ⟨s, hs⟩
    exact le_add_of_nonneg_right (Real.log_nonneg ((one_le_div hs.1).mpr hs.2))
  · intro s hs r hr hsr
    exact add_le_add_right (Real.log_le_log (div_pos hR hr.1)
      (div_le_div_of_nonneg_left hR.le hs.1 hsr)) 1

private theorem log_shift {R s r : ℝ} (hs : 0 < s) (hsr : s ≤ r) (hr : r ≤ R) :
    1 + Real.log (R / s) = (1 + Real.log (R / r)) + Real.log (r / s) := by
  have hr₀ := hs.trans_le hsr
  have hR := hr₀.trans_le hr
  rw [Real.log_div hR.ne' hs.ne', Real.log_div hR.ne' hr₀.ne',
    Real.log_div hr₀.ne' hs.ne']
  ring

private theorem rpow_ratio {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (a : ℝ) :
    s ^ a / r ^ a = Real.exp (-a * Real.log (r / s)) := by
  rw [← Real.div_rpow hs.le hr.le, Real.rpow_def_of_pos (div_pos hs hr),
    Real.log_div hs.ne' hr.ne', Real.log_div hr.ne' hs.ne']
  congr 1
  ring

private theorem exp_mul_pow_bound {a m q : ℝ} (ha : 0 < a) (hm : 0 < m) (hq : 0 ≤ q) :
    Real.exp (-a * q) * (1 + q) ^ m ≤ (1 + m / a) ^ m := by
  have h : 1 + q ≤ (1 + m / a) * Real.exp (a / m * q) := by
    calc
      1 + q ≤ 1 + q + (m / a + a / m * q) := le_add_of_nonneg_right (by positivity)
      _ = (1 + m / a) * (a / m * q + 1) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)
  calc
    _ ≤ Real.exp (-a * q) * ((1 + m / a) * Real.exp (a / m * q)) ^ m :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h hm.le) (Real.exp_pos _).le
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul,
        mul_left_comm, ← Real.exp_add, show -a * q + a / m * q * m = 0 by field_simp; ring,
        Real.exp_zero, mul_one]

/-- Section 4. The ratio for the logarithmic gauge is bounded
independently of the two radii and the diameter. -/
theorem log_pow_ratio {a m : ℝ} (ha : 0 < a) (hm : 0 < m) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ D : ℝ, 0 < D → ∀ s r : ℝ, 0 < s → s ≤ r → r ≤ D →
      let q := Real.log (r / s)
      let g := fun t : ℝ => t ^ a * (1 + Real.log (D / t)) ^ m
      g s / g r ≤ Real.exp (-a * q) * (1 + q) ^ m ∧
        Real.exp (-a * q) * (1 + q) ^ m ≤ K := by
  refine ⟨(1 + m / a) ^ m, Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) hm.le, ?_⟩
  intro D hD s r hs hsr hr
  have hr₀ := hs.trans_le hsr
  have hq := Real.log_nonneg ((one_le_div hs).mpr hsr)
  have hL := (log_weight_regular hD).2.1 r ⟨hr₀, hr⟩
  have hL₀ := zero_lt_one.trans_le hL
  refine ⟨?_, exp_mul_pow_bound ha hm hq⟩
  dsimp only
  rw [mul_div_mul_comm, rpow_ratio hs hr₀, log_shift hs hsr hr,
    ← Real.div_rpow (add_nonneg hL₀.le hq) hL₀.le]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hm.le)
    (Real.exp_pos _).le
  rw [add_div, div_self hL₀.ne']
  exact add_le_add_right (div_le_self hq hL) 1

private theorem exp_sqrt_bound {a A q : ℝ} (ha : 0 < a) (hq : 0 ≤ q) :
    Real.exp (-a * q + A * Real.sqrt q) ≤ Real.exp (A ^ 2 / (4 * a)) := by
  rw [Real.exp_le_exp, le_div_iff₀ (by positivity : 0 < 4 * a)]
  have heq := congrArg (fun x => 4 * a ^ 2 * x) (Real.sq_sqrt hq)
  nlinarith only [heq, sq_nonneg (2 * a * Real.sqrt q - A)]

/-- Section 5. The square-root exponential has a uniform
comparison constant by completion of the square. -/
theorem exp_sqrt_ratio {a A : ℝ} (ha : 0 < a) (hA : 0 < A) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ D : ℝ, 0 < D → ∀ s r : ℝ, 0 < s → s ≤ r → r ≤ D →
      let q := Real.log (r / s)
      let g := fun t : ℝ => t ^ a * Real.exp (A * Real.sqrt (1 + Real.log (D / t)))
      g s / g r ≤ Real.exp (-a * q + A * Real.sqrt q) ∧
        Real.exp (-a * q + A * Real.sqrt q) ≤ K := by
  refine ⟨Real.exp (A ^ 2 / (4 * a)), Real.one_le_exp (by positivity), ?_⟩
  intro D hD s r hs hsr hr
  have hr₀ := hs.trans_le hsr
  have hq := Real.log_nonneg ((one_le_div hs).mpr hsr)
  have hL := (log_weight_regular hD).2.1 r ⟨hr₀, hr⟩
  have hL₀ := zero_le_one.trans hL
  have hsqrt : Real.sqrt ((1 + Real.log (D / r)) + Real.log (r / s)) ≤
      Real.sqrt (1 + Real.log (D / r)) + Real.sqrt (Real.log (r / s)) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [add_sq, Real.sq_sqrt hL₀, Real.sq_sqrt hq]
    exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _
  refine ⟨?_, exp_sqrt_bound ha hq⟩
  dsimp only
  rw [mul_div_mul_comm, rpow_ratio hs hr₀, log_shift hs hsr hr,
    ← Real.exp_sub, ← Real.exp_add, Real.exp_le_exp]
  refine add_le_add_right ?_ _
  rw [sub_le_iff_le_add, add_comm _ (A * _), ← mul_add]
  exact mul_le_mul_of_nonneg_left hsqrt hA.le

/-- On positive radii up to `R`, the logarithmic factor is at least one
and decreases as the radius increases. -/
theorem log_pow_regular {m R : ℝ} (hm : 0 < m) (hR : 0 < R) :
    let W := fun s : ℝ => (1 + Real.log (R / s)) ^ m
    ContinuousOn W (Ioc 0 R) ∧ (∀ s ∈ Ioc 0 R, 1 ≤ W s) ∧ AntitoneOn W (Ioc 0 R) := by
  obtain ⟨hc, hl, hanti⟩ := log_weight_regular hR
  exact ⟨hc.rpow_const (fun _ _ => Or.inr hm.le),
    fun s hs => Real.one_le_rpow (hl s hs) hm.le,
    fun s hs r hr hsr =>
      Real.rpow_le_rpow (zero_le_one.trans (hl r hr)) (hanti hs hr hsr) hm.le⟩

/-- The critical correction factor has the same monotonicity and lower bound. -/
theorem exp_sqrt_regular {A R : ℝ} (hA : 0 < A) (hR : 0 < R) :
    let W := fun s : ℝ => Real.exp (A * Real.sqrt (1 + Real.log (R / s)))
    ContinuousOn W (Ioc 0 R) ∧ (∀ s ∈ Ioc 0 R, 1 ≤ W s) ∧ AntitoneOn W (Ioc 0 R) := by
  obtain ⟨hc, _, hanti⟩ := log_weight_regular hR
  exact ⟨(continuousOn_const.mul hc.sqrt).rexp,
    fun s _ => Real.one_le_exp (mul_nonneg hA.le (Real.sqrt_nonneg _)),
    fun _ hs _ hr hsr =>
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hanti hs hr hsr)) hA.le)⟩

private theorem tendsto_rpow_mul_of_ratio {a C R : ℝ} {W : ℝ → ℝ}
    (ha : 0 < a) (hR : 0 < R) (hW : ∀ s ∈ Ioc 0 R, 1 ≤ W s)
    (hcmp : ∀ s ∈ Ioc 0 R, s ^ (a / 2) * W s / (R ^ (a / 2) * W R) ≤ C) :
    Tendsto (fun s => s ^ a * W s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have he : 0 < a / 2 := half_pos ha
  have ht : Tendsto (fun s : ℝ => s ^ (a / 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.zero_rpow he.ne'] using
      (Real.continuous_rpow_const he.le).continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  have hu := ht.mul_const (C * (R ^ (a / 2) * W R))
  rw [zero_mul] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [Ioc_mem_nhdsGT hR] with s hs
    exact mul_nonneg (Real.rpow_nonneg hs.1.le _) (zero_le_one.trans (hW s hs))
  · filter_upwards [Ioc_mem_nhdsGT hR] with s hs
    have hWR : 0 < W R := zero_lt_one.trans_le (hW R ⟨hR, le_rfl⟩)
    have h := (div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos hR _) hWR)).mp (hcmp s hs)
    calc
      _ = s ^ (a / 2) * (s ^ (a / 2) * W s) := by
        rw [← mul_assoc, ← Real.rpow_add hs.1, add_halves]
      _ ≤ _ := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hs.1.le _)

/-- Section 4. After division by the radius the strict Taylor bound vanishes. -/
theorem tendsto_rpow_mul_log_pow {a m R : ℝ} (ha : 0 < a) (hm : 0 < m) (hR : 0 < R) :
    Tendsto (fun s : ℝ => s ^ a * (1 + Real.log (R / s)) ^ m) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := log_pow_ratio (half_pos ha) hm
  exact tendsto_rpow_mul_of_ratio (C := C) ha hR (log_pow_regular hm hR).2.1
    (fun s hs => (hC R hR s R hs.1 hs.2 le_rfl).1.trans (hC R hR s R hs.1 hs.2 le_rfl).2)

/-- Section 5. The critical Taylor bound also vanishes after division by radius. -/
theorem tendsto_rpow_mul_exp_sqrt {a A R : ℝ} (ha : 0 < a) (hA : 0 < A) (hR : 0 < R) :
    Tendsto (fun s : ℝ => s ^ a * Real.exp (A * Real.sqrt (1 + Real.log (R / s))))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := exp_sqrt_ratio (half_pos ha) hA
  exact tendsto_rpow_mul_of_ratio (C := C) ha hR (exp_sqrt_regular hA hR).2.1
    (fun s hs => (hC R hR s R hs.1 hs.2 le_rfl).1.trans (hC R hR s R hs.1 hs.2 le_rfl).2)

private theorem dyadic_tails_of_ratio {a C K R : ℝ} {W : ℝ → ℝ}
    (ha : 0 < a) (hC : 1 ≤ C) (hR : 0 < R) (hW : ∀ s ∈ Ioc 0 R, 1 ≤ W s)
    (hstep : C * 2 ^ (a / 2) ≤ K)
    (htail : C * (1 - (1 / 2 : ℝ) ^ (a / 2))⁻¹ ≤ K)
    (hcmp : ∀ s r : ℝ, 0 < s → s ≤ r → r ≤ R →
      s ^ (a / 2) * W s / (r ^ (a / 2) * W r) ≤ C) :
    let d := fun j : ℕ => R / (2 : ℝ) ^ j
    (∀ j, W (d (j + 1)) ≤ K * W (d j)) ∧
    ∀ t : ℝ, t = a ∨ t = 1 + a → ∀ j : ℕ,
      Summable (fun k : ℕ => d (j + k) ^ t * W (d (j + k))) ∧
      tsum (fun k : ℕ => d (j + k) ^ t * W (d (j + k))) ≤ K * d j ^ t * W (d j) := by
  intro d
  let e := a / 2
  have he : 0 < e := half_pos ha
  have hd (j : ℕ) : 0 < d j := div_pos hR (by positivity)
  have hdR (j : ℕ) : d j ≤ R := div_le_self hR.le (one_le_pow₀ (by norm_num))
  have hw (j : ℕ) : 0 < W (d j) := zero_lt_one.trans_le (hW (d j) ⟨hd j, hdR j⟩)
  have hscale (j k : ℕ) : d (j + k) ^ e * W (d (j + k)) ≤ C * (d j ^ e * W (d j)) := by
    have hjk : d (j + k) ≤ d j := div_le_div_of_nonneg_left hR.le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))
    exact (div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos (hd j) _) (hw j))).mp
      (hcmp _ _ (hd (j + k)) hjk (hdR j))
  have hsplit (j k : ℕ) : d (j + k) = (1 / 2 : ℝ) ^ k * d j := by
    dsimp only [d]
    rw [pow_add, div_pow, one_pow]
    ring
  constructor
  · intro j
    have hone : d j = 2 * d (j + 1) := by rw [hsplit, pow_one]; ring
    have hp : d j ^ e = 2 ^ e * d (j + 1) ^ e := by
      rw [hone, Real.mul_rpow (by norm_num) (hd _).le]
    refine le_of_mul_le_mul_left ?_ (Real.rpow_pos_of_pos (hd (j + 1)) e)
    calc
      _ ≤ C * (d j ^ e * W (d j)) := hscale j 1
      _ = d (j + 1) ^ e * (C * 2 ^ e * W (d j)) := by rw [hp]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hstep (hw j).le)
        (Real.rpow_nonneg (hd _).le _)
  intro t ht j
  have het : e ≤ t - e := by
    dsimp only [e]
    rcases ht with rfl | rfl <;> linarith
  let ρ := (1 / 2 : ℝ) ^ e
  have hρ : 0 ≤ ρ := Real.rpow_nonneg (by norm_num) _
  have hρ' : ρ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) he
  have hC₀ := zero_le_one.trans hC
  have hj := mul_nonneg (Real.rpow_nonneg (hd j).le t) (hw j).le
  have hbound (k : ℕ) : d (j + k) ^ t * W (d (j + k)) ≤
      C * (d j ^ t * W (d j)) * ρ ^ k := by
    have hpow (i : ℕ) : d i ^ (t - e) * d i ^ e = d i ^ t := by
      rw [← Real.rpow_add (hd i), sub_add_cancel]
    calc
      _ = d (j + k) ^ (t - e) * (d (j + k) ^ e * W (d (j + k))) := by
        rw [← mul_assoc, hpow]
      _ ≤ d (j + k) ^ (t - e) * (C * (d j ^ e * W (d j))) :=
        mul_le_mul_of_nonneg_left (hscale j k) (Real.rpow_nonneg (hd _).le _)
      _ = C * (d j ^ t * W (d j)) * ((1 / 2 : ℝ) ^ (t - e)) ^ k := by
        rw [hsplit, Real.mul_rpow (by positivity) (hd j).le,
          ← Real.rpow_natCast_mul (by norm_num : 0 ≤ (1 / 2 : ℝ)), mul_comm (k : ℝ),
          Real.rpow_mul_natCast (by norm_num : 0 ≤ (1 / 2 : ℝ)), ← hpow j]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity)
          (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) het) k)
        (mul_nonneg hC₀ hj)
  have hgeom := (summable_geometric_of_lt_one hρ hρ').mul_left (C * (d j ^ t * W (d j)))
  have hsum := Summable.of_nonneg_of_le
    (fun k => mul_nonneg (Real.rpow_nonneg (hd _).le _) (hw _).le) hbound hgeom
  refine ⟨hsum, (hsum.tsum_le_tsum hbound hgeom).trans ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hρ hρ']
  calc
    _ = C * (1 - ρ)⁻¹ * (d j ^ t * W (d j)) := by ring
    _ ≤ K * (d j ^ t * W (d j)) := mul_le_mul_of_nonneg_right htail hj
    _ = _ := (mul_assoc _ _ _).symm

/-- Section 4. Uniform dyadic bounds for the logarithmic weight. -/
theorem log_pow_dyadic_tails {a m : ℝ} (ha : 0 < a) (hm : 0 < m) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ R : ℝ, 0 < R →
      let W := fun s : ℝ => (1 + Real.log (R / s)) ^ m
      let d := fun j : ℕ => R / (2 : ℝ) ^ j
      ContinuousOn W (Ioc 0 R) ∧ (∀ s ∈ Ioc 0 R, 0 < W s) ∧ AntitoneOn W (Ioc 0 R) ∧
      (∀ j, W (d (j + 1)) ≤ K * W (d j)) ∧
      ∀ t : ℝ, t = a ∨ t = 1 + a → ∀ j : ℕ,
        Summable (fun k : ℕ => d (j + k) ^ t * W (d (j + k))) ∧
        tsum (fun k : ℕ => d (j + k) ^ t * W (d (j + k))) ≤ K * d j ^ t * W (d j) := by
  obtain ⟨C, hC, hratio⟩ := log_pow_ratio (half_pos ha) hm
  let K := max 1 (max (C * 2 ^ (a / 2)) (C * (1 - (1 / 2 : ℝ) ^ (a / 2))⁻¹))
  refine ⟨K, le_max_left _ _, ?_⟩
  intro R hR
  obtain ⟨hc, hW, hanti⟩ := log_pow_regular hm hR
  refine ⟨hc, fun s hs => zero_lt_one.trans_le (hW s hs), hanti,
    dyadic_tails_of_ratio ha hC hR hW ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)) ?_⟩
  intro s r hs hsr hr
  obtain ⟨h₁, h₂⟩ := hratio R hR s r hs hsr hr
  exact h₁.trans h₂

/-- Section 5. Uniform dyadic bounds for the critical weight. -/
theorem exp_sqrt_dyadic_tails {a A : ℝ} (ha : 0 < a) (hA : 0 < A) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ R : ℝ, 0 < R →
      let W := fun s : ℝ => Real.exp (A * Real.sqrt (1 + Real.log (R / s)))
      let d := fun j : ℕ => R / (2 : ℝ) ^ j
      ContinuousOn W (Ioc 0 R) ∧ (∀ s ∈ Ioc 0 R, 0 < W s) ∧ AntitoneOn W (Ioc 0 R) ∧
      (∀ j, W (d (j + 1)) ≤ K * W (d j)) ∧
      ∀ t : ℝ, t = a ∨ t = 1 + a → ∀ j : ℕ,
        Summable (fun k : ℕ => d (j + k) ^ t * W (d (j + k))) ∧
        tsum (fun k : ℕ => d (j + k) ^ t * W (d (j + k))) ≤ K * d j ^ t * W (d j) := by
  obtain ⟨C, hC, hratio⟩ := exp_sqrt_ratio (half_pos ha) hA
  let K := max 1 (max (C * 2 ^ (a / 2)) (C * (1 - (1 / 2 : ℝ) ^ (a / 2))⁻¹))
  refine ⟨K, le_max_left _ _, ?_⟩
  intro R hR
  obtain ⟨hc, hW, hanti⟩ := exp_sqrt_regular hA hR
  refine ⟨hc, fun s hs => zero_lt_one.trans_le (hW s hs), hanti,
    dyadic_tails_of_ratio ha hC hR hW ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)) ?_⟩
  intro s r hs hsr hr
  obtain ⟨h₁, h₂⟩ := hratio R hR s r hs hsr hr
  exact h₁.trans h₂


end EndpointFN.Analysis
