module

public import EndpointFN.Frozen.InFamily
public import EndpointFN.Frozen.HomogeneousSolution
public import EndpointFN.Frozen.LpSolution
import EndpointFN.Foundation.SemiconvexReduction
import EndpointFN.Foundation.SemiconvexABP
import EndpointFN.Foundation.Viscosity
import EndpointFN.Foundation.Ambient

/-! # Equivalence on the homogeneous equation

The reverse implication uses a local argument with smooth comparison functions.
A contact estimate for semiconvex approximations is uniform in the regularization.
Mollification of a strict Sobolev test and a quadratic boundary gap then give
the two exclusions at exponent n. The argument applies on each open test set.
-/

public section

open Set MeasureTheory Filter

namespace EndpointFN.Foundation

theorem V3_zero_equivalence :
    ∀ (n : ℕ) (l L p : ℝ), 2 ≤ n → 0 < l → l ≤ L → (n : ℝ) ≤ p →
    ∀ F : Sym n → ℝ, in_family l L F →
    ∀ U : Set (Point n), IsOpen U → ∀ u : Point n → ℝ,
      lp_solution p F U u (fun _ => 0) ↔ homogeneous_solution F U u :=
  V3_zero_equivalence_of_semiconvex_abp
    (fun _ _ _ hn hl _ _ hF => semiconvex_abp (by omega) hl hF)

variable {n : ℕ} {l L p : ℝ} {F : Sym n → ℝ} {U V : Set (Point n)}
  {u f v : Point n → ℝ} {H : Point n → Sym n}

theorem lp_zero_of_homogeneous (hn : 2 ≤ n) (hl : 0 < l) (hlL : l ≤ L)
    (hp : (n : ℝ) ≤ p) (hF : in_family l L F) (hu : homogeneous_solution F U u) :
    lp_solution p F U u (fun _ => 0) :=
  (V3_zero_equivalence n l L p hn hl hlL hp F hF U hu.1 u).mpr hu

theorem lp_n_zero_of_homogeneous (hn : 2 ≤ n) (hl : 0 < l) (hlL : l ≤ L)
    (hF : in_family l L F) (hu : homogeneous_solution F U u) :
    lp_solution (n : ℝ) F U u (fun _ => 0) :=
  lp_zero_of_homogeneous hn hl hlL le_rfl hF hu

/-- The ambient W²,ⁿ contact exclusion with the residual signs of the zero-datum equation. -/
theorem ambient_exclusion_of_homogeneous (hn : 2 ≤ n) (hl : 0 < l) (hlL : l ≤ L)
    (hF : in_family l L F) (hu : homogeneous_solution F U u)
    (hv : sobolev_test (n : ℝ) U v H) (hV : IsOpen V) (hVU : V ⊆ U)
    {ε : ℝ} (hε : 0 < ε) :
    ((∀ᵐ z ∂volume.restrict V, ε ≤ -F (H z)) →
      ∀ x ∈ V, ¬ IsLocalMaxOn (u - v) U x) ∧
    ((∀ᵐ z ∂volume.restrict V, -F (H z) ≤ -ε) →
      ∀ x ∈ V, ¬ IsLocalMinOn (u - v) U x) := by
  have h := (lp_solution_iff_ambient.mp
    (lp_n_zero_of_homogeneous hn hl hlL hF hu)).2.2.2 v H hv V hV hVU ε hε
  constructor
  · intro hb
    exact h.1 (hb.mono fun z hz => by linarith only [hz])
  · intro hb
    exact h.2 (hb.mono fun z hz => by linarith only [hz])

theorem lp_ae_zero_iff_homogeneous (hn : 2 ≤ n) (hl : 0 < l) (hlL : l ≤ L)
    (hp : (n : ℝ) ≤ p) (hF : in_family l L F) (hU : IsOpen U)
    (hf : f =ᵐ[volume.restrict U] (fun _ => 0)) :
    lp_solution p F U u f ↔ homogeneous_solution F U u :=
  (V3_ae_invariance n p F U u f _ hf).trans (V3_zero_equivalence n l L p hn hl hlL hp F hF U hU u)

end EndpointFN.Foundation
end
