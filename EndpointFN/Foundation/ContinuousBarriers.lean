module

public import EndpointFN.Foundation.BarrierSeries
import EndpointFN.Foundation.GlobalContacts
import EndpointFN.Foundation.LocalContactBarrier
import EndpointFN.Foundation.ContactDecay
import EndpointFN.Foundation.LargeBallDirichlet
import EndpointFN.Foundation.Pucci
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Strong barriers for continuous nonnegative sources

Solve on a larger ball and obtain all coordinate bounds on the unit ball.
The auxiliary convex equation uses upper coefficient L+l, so it always
has the strict spread needed for the trace estimate. Monotonicity returns
the desired one-sided inequality, including the case L=l.
-/

public section

open MeasureTheory Set Metric Filter
open scoped ENNReal

namespace EndpointFN.Foundation

variable {n : ℕ} {p l L : ℝ}

theorem exists_continuous_barriers (hn : 2 ≤ n) (hl : 0 < l) (hlL : l ≤ L)
    (hp : (n:ℝ) ≤ p) :
    ∃ B : ℝ, 0 < B ∧ ∀ f : Point n → ℝ, Continuous f → HasCompactSupport f →
      (∀ y, 0 ≤ f y) →
      ∃ (w : Point n → ℝ) (d : Fin n → Point n → ℝ) (H : Point n → Sym n),
        ContinuousOn w (closedBall 0 1) ∧
        (∀ x ∈ closedBall 0 1, 0 ≤ w x ∧ w x ≤ B * (eLpNorm f n volume).toReal) ∧
        (∀ i, weak_partial (ball 0 1) w (d i) i) ∧
        (∀ i j, weak_partial (ball 0 1) (d i) (fun x => (H x).val i j) j) ∧
        (∀ i, eLpNorm (d i) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤
          ENNReal.ofReal B * (eLpNorm f (ENNReal.ofReal p) volume + eLpNorm f n volume)) ∧
        (∀ i j, eLpNorm (fun x => (H x).val i j) (ENNReal.ofReal p)
          (volume.restrict (ball 0 1)) ≤
          ENNReal.ofReal B * (eLpNorm f (ENNReal.ofReal p) volume + eLpNorm f n volume)) ∧
        (∀ᵐ x ∂volume.restrict (ball 0 1), pucci L l (H x) ≤ -f x) := by
  have hp' : 1 ≤ p := le_trans (by exact_mod_cast (show 1 ≤ n by omega)) hp
  have hL : l < L+l := by linarith
  obtain ⟨K,hK,hdir⟩ := exists_large_ball_pucci_solution hn hl hL.le
  obtain ⟨q,hq,hqn,A,hA,C,hC,hdecay⟩ := exists_contact_decay hn hl hL
  have hAp := zero_lt_one.trans hA
  let ε := (1/2) / A^p / (16:ℝ)^n
  have he : 0 < ε := by unfold ε; positivity
  have hsmall : 16^n*ε*A^p ≤ 1/2 := by
    unfold ε
    rw [mul_div_cancel₀ _ (by positivity : (16:ℝ)^n ≠ 0),
      div_mul_cancel₀ _ (by positivity : A^p ≠ 0)]
  obtain ⟨δ,hδ,hstep⟩ := hdecay ε he
  obtain ⟨B,hB,hbar⟩ := strong_barrier_of_local_contact_estimates n hp' hl hL.le
    (zero_lt_one.trans hq) (hqn.trans_le hp) hδ hA (by linarith : 1 ≤ C) hK
  refine ⟨B,hB,?_⟩
  intro f hc hs hf
  by_cases hz : f = 0
  · subst f
    exact strong_barrier_zero hp' hB
  obtain ⟨v,M,hM,hMb,hv,hvb,hvs,hvp⟩ := hdir f hc hs hf hz
  let G := fun k : ℕ => good_contacts v (A^k*M)
  have hmono (k) : G k ⊆ G (k+1) :=
    good_contacts_mono (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA.le
      (Nat.le_succ k)) hM.le)
  have hne : (G 0).Nonempty := by
    simpa only [G,pow_zero,one_mul] using good_contacts_nonempty hv hM hvb
  have hpos (k : ℕ) : 0 < A^k*M := by positivity
  have hvb' (x) (hx : x ∈ closedBall (0:Point n) 1) :
      0 ≤ v x ∧ v x ≤ K * (eLpNorm f n volume).toReal := by
    obtain ⟨h₁,h₂⟩ := hvb x (closedBall_subset_closedBall (by norm_num : (1:ℝ) ≤ 4096) hx)
    exact ⟨h₁,by linarith⟩
  have hstep' := hstep f v hc hf hv hvs hvp
  have hbr := hbar ε he.le hsmall M hM f hc hs hf hMb G
    (fun _ => isCompact_good_contacts hv _) (fun _ => upper_contacts_subset)
    hmono hne (by
      intro k y hy r hr hr' hgood
      obtain ⟨_,_,_,hd⟩ := hstep' _ (hpos k) y hy
      unfold G
      rw [pow_succ',mul_assoc A]
      exact (hd r hr hr' hgood).2)
    v (hv.mono (closedBall_subset_closedBall (by norm_num))) hvb' hvp (by
      intro k x hx hx' hgood
      obtain ⟨a,ha,hlo,hest⟩ := hstep' _ (hpos k) x hx
      refine ⟨a,ha.trans (mul_le_mul_of_nonneg_right hC (hpos k).le),?_,?_⟩
      · intro y hy
        apply hlo
        rw [mem_closedBall]
        linarith only [dist_triangle y x 0,mem_ball.mp hy,mem_ball.mp hx']
      · intro r hr hr'
        exact (hest r hr (by linarith) ⟨x,mem_ball_self hr,hgood⟩).1)
  obtain ⟨w,d,H,hw,hb,hd,hH,hed,heH,ha⟩ := hbr
  refine ⟨w,d,H,hw,hb,hd,hH,hed,heH,?_⟩
  filter_upwards [ha] with x hx
  exact (pucci_mono_weights (show L ≤ L+l by linarith) le_rfl (H x)).trans hx

end EndpointFN.Foundation
end
