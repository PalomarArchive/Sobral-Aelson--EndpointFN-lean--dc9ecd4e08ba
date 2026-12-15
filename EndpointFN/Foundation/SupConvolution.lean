module

public import EndpointFN.Foundation.PerronBasic
public import Mathlib.Analysis.Convex.Function
import EndpointFN.Foundation.PerronTranslation
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Interior sup-convolution of an ordinary subsolution

On a slightly larger closed ball we maximize u(z) − c ‖z − y‖² over z. A single
choice of c ensures both uniform approximation on the inner closed ball and
enough room to translate a maximizing point at every interior contact. The
operator is unchanged under these translations.

The compact extremum, penalty and affine expansion arguments adapt the
corresponding proofs for inf-convolution.
-/

public section

open Set Metric

namespace EndpointFN.Foundation

variable {n : ℕ} {F : Sym n → ℝ} {U K : Set (Point n)} {u : Point n → ℝ}
  {x : Point n} {ε ρ r : ℝ}

/-- For a large enough penalty, any competitor at least as good as the point
itself lies close to the point and gives an error at most ε. -/
theorem exists_sup_convolution_penalty (hK : IsCompact K) (hne : K.Nonempty)
    (hu : ContinuousOn u K) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ K, ∀ z ∈ K, u y ≤ u z - c * ‖z - y‖ ^ 2 →
      ‖z - y‖ < ρ ∧ u z - c * ‖z - y‖ ^ 2 ≤ u y + ε := by
  obtain ⟨a, ha, hmin⟩ := hK.exists_isMinOn hne hu
  obtain ⟨b, _, hmax⟩ := hK.exists_isMaxOn hne hu
  obtain ⟨δ, hδ, huc⟩ :=
    Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hu) ε hε
  let d := min ρ δ
  have hd : 0 < d := lt_min hρ hδ
  let c := (u b - u a + 1) / d ^ 2
  have hc : 0 < c := div_pos (add_pos_of_nonneg_of_pos (sub_nonneg.mpr (hmax ha)) zero_lt_one)
    (sq_pos_of_pos hd)
  refine ⟨c, hc, ?_⟩
  intro y hy z hz hbetter
  have hsmall : ‖z - y‖ < d := by
    by_contra! hfar
    have hlarge := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hfar 2) hc.le
    rw [show c * d ^ 2 = u b - u a + 1 from div_mul_cancel₀ _ (by positivity)] at hlarge
    have hlow : u a ≤ u y := hmin hy
    have hhigh : u z ≤ u b := hmax hz
    linarith only [hlarge, hbetter, hlow, hhigh]
  have hdist : dist z y < δ := by
    rw [dist_eq_norm]
    exact hsmall.trans_le (min_le_right _ _)
  have hval := huc z hz y hy hdist
  rw [Real.dist_eq] at hval
  refine ⟨hsmall.trans_le (min_le_left _ _), ?_⟩
  linarith only [(abs_lt.mp hval).2, mul_nonneg hc.le (sq_nonneg ‖z - y‖)]

/-- Adding the quadratic cancels the curvature of every competitor, leaving
a supremum of affine functions on the whole space. -/
theorem convexOn_sup_convolution {c : ℝ} {w : Point n → ℝ}
    (hle : ∀ y, ∀ z ∈ K, u z - c * ‖z - y‖ ^ 2 ≤ w y)
    (hatt : ∀ y, ∃ z ∈ K, w y = u z - c * ‖z - y‖ ^ 2) :
    ConvexOn ℝ univ (fun y => w y + c * ‖y‖ ^ 2) := by
  have hform (y z : Point n) : u z - c * ‖z - y‖ ^ 2 + c * ‖y‖ ^ 2 =
      u z - c * (‖z‖ ^ 2 - 2 * inner ℝ z y) := by
    rw [norm_sub_sq_real]
    ring
  refine ⟨convex_univ, ?_⟩
  intro y _ t _ a b ha hb hab
  obtain ⟨z, hz, he⟩ := hatt (a • y + b • t)
  simp only [smul_eq_mul, he]
  calc
    _ = a * (u z - c * ‖z - y‖ ^ 2 + c * ‖y‖ ^ 2) +
        b * (u z - c * ‖z - t‖ ^ 2 + c * ‖t‖ ^ 2) := by
      rw [hform, hform, hform, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        show b = 1 - a by linarith only [hab]]
      ring
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add_left (hle y z hz) _) ha)
      (mul_le_mul_of_nonneg_left (add_le_add_left (hle t z hz) _) hb)

/-- On any closed ball compactly contained in the domain, approximate u from
above by a globally semiconvex function that remains an ordinary subsolution
on the open ball. No ellipticity or normalization is needed. -/
theorem exists_semiconvex_subsolution (hu : ordinary_subsolution F U u)
    (hr : 0 < r) (hB : closedBall x r ⊆ U) (hε : 0 < ε) :
    ∃ (q : Point n → ℝ) (c : ℝ), 0 < c ∧ ConvexOn ℝ univ q ∧
      (∀ y ∈ closedBall x r, u y ≤ q y - c * ‖y‖ ^ 2 ∧ q y - c * ‖y‖ ^ 2 ≤ u y + ε) ∧
      ordinary_subsolution F (ball x r) (fun y => q y - c * ‖y‖ ^ 2) := by
  obtain ⟨ρ, hρ, hKU⟩ := (isCompact_closedBall x r).exists_cthickening_subset_open hu.1 hB
  let K := cthickening ρ (closedBall x r)
  have hK : IsCompact K := (isCompact_closedBall x r).cthickening
  have hBK : closedBall x r ⊆ K := self_subset_cthickening _
  have hne : K.Nonempty := ⟨x, hBK (mem_closedBall_self hr.le)⟩
  have huK := hu.2.1.mono hKU
  obtain ⟨c, hc, hnear⟩ := exists_sup_convolution_penalty hK hne huK hρ hε
  let cost := fun y z => u z - c * ‖z - y‖ ^ 2
  let w := fun y => sSup (Set.image (cost y) K)
  have hcost (y) : ContinuousOn (cost y) K := huK.sub (by fun_prop)
  have hle (y) (z) (hz : z ∈ K) : u z - c * ‖z - y‖ ^ 2 ≤ w y :=
    le_csSup (hK.bddAbove_image (hcost y)) (mem_image_of_mem (cost y) hz)
  have hatt (y) : ∃ z ∈ K, w y = u z - c * ‖z - y‖ ^ 2 := by
    obtain ⟨z, hz, he⟩ := (hK.image_of_continuousOn (hcost y)).sSup_mem (hne.image (cost y))
    exact ⟨z, hz, he.symm⟩
  have hself (y) (hy : y ∈ K) : u y ≤ w y := by
    simpa only [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, sub_zero]
      using hle y y hy
  have hq := convexOn_sup_convolution hle hatt
  refine ⟨fun y => w y + c * ‖y‖ ^ 2, c, hc, hq, ?_, ?_⟩
  · intro y hy
    rw [add_sub_cancel_right]
    obtain ⟨z, hz, he⟩ := hatt y
    have hyw := hself y (hBK hy)
    refine ⟨hyw, ?_⟩
    rw [he]
    exact (hnear y (hBK hy) z hz (hyw.trans_eq he)).2
  · have hcont := continuousOn_univ.mp (hq.continuousOn isOpen_univ)
    simp only [add_sub_cancel_right]
    have hw : Continuous w := by
      have hw' : Continuous (fun y => w y + c * ‖y‖ ^ 2 - c * ‖y‖ ^ 2) :=
        hcont.sub (continuous_const.mul (continuous_norm.pow 2))
      simpa only [add_sub_cancel_right] using hw'
    apply ordinary_subsolution_of_support isOpen_ball hw.continuousOn
    intro y hy
    obtain ⟨z, hz, he⟩ := hatt y
    have hyK := hBK (ball_subset_closedBall hy)
    have hd := (hnear y hyK z hz ((hself y hyK).trans_eq he)).1
    let a := z - y
    have ht (t) (h : t ∈ ball x r) : t + a ∈ K := by
      apply mem_cthickening_of_dist_le (t + a) t ρ _ (ball_subset_closedBall h)
      rw [dist_eq_norm, add_sub_cancel_left]
      exact hd.le
    have hs := ordinary_subsolution_translate hu a (c * ‖a‖ ^ 2)
    refine ⟨ball x r, hy, Subset.rfl, _, restrict_ordinary_subsolution hs isOpen_ball
      (fun _ h => hKU (ht _ h)), ?_, ?_⟩
    · rw [show y + a = z by dsimp only [a]; abel, he]
    · intro t h
      simpa only [add_sub_cancel_left] using hle t (t + a) (ht t h)

end EndpointFN.Foundation

end
