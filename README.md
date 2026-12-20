# Endpoint differentiability moduli, in Lean 4

This repository contains a Lean 4 formalization, built on [Mathlib](https://github.com/leanprover-community/mathlib4), of the main results in Sections 2–7 of

> Aelson Sobral and Eduardo V. Teixeira, *Endpoint Differentiability Moduli for Fully Nonlinear Elliptic Equations*, <https://arxiv.org/abs/2609.16326>, 2026.

[![Lean build and audit](https://github.com/Sobral-Aelson/EndpointFN-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/Sobral-Aelson/EndpointFN-lean/actions/workflows/lean.yml) [![PALOMAR verification](https://github.com/Sobral-Aelson/EndpointFN-lean/actions/workflows/palomar.yml/badge.svg)](https://github.com/Sobral-Aelson/EndpointFN-lean/actions/workflows/palomar.yml)

[Paper (PDF)](https://arxiv.org/pdf/2609.16326) · [Blueprint (PDF)](docs/blueprint.pdf) · [Dependency graph (HTML)](docs/dependencies.html) · [Errata and deviations](docs/ERRATA-AND-DEVIATIONS.md) · [Proof sources](NOTICE.md)

## Main estimates

We prove pointwise Taylor estimates and interior gradient bounds for $L^p$-viscosity solutions of $F(D^2u)=f$ with finite $p\gt n$ and $\alpha \le 1-n/p$. The main theorem [`EndpointFN.endpoint_family`](EndpointFN/Frozen/EndpointFamily.lean) chooses one admissible homogeneous exponent $\alpha$ and decay constant $H$ for both regimes. It does not assert that $\alpha$ is optimal.

For $0 \lt d \lt R$, the Taylor remainder has a factor $d^{1+\alpha}$. The remaining dependence on distance is

| Regime | Correction factor | Pointwise estimate | Interior estimate |
| --- | --- | --- | --- |
| $\alpha \lt 1-n/p$ | $(1+\log(R/d))^m$ | [Theorem 4.1](EndpointFN/Frozen/PointwiseLog.lean) | [Corollary 4.5](EndpointFN/Frozen/InteriorGradientLog.lean) |
| $\alpha = 1-n/p$ | $\exp(A\sqrt{1+\log(R/d)})$ | [Theorem 5.1](EndpointFN/Frozen/PointwiseCritical.lean) | [Corollary 5.3](EndpointFN/Frozen/InteriorGradientCritical.lean) |

The linked statements give the restrictions on the parameters and the factors involving the affine excess and the data. For the exact relationship with the submitted paper, see the [two corrections in §7 and nine other differences](docs/ERRATA-AND-DEVIATIONS.md).

## Build and check

With Git and [Elan](https://github.com/leanprover/elan) installed, run these commands from the repository root. [`lean-toolchain`](lean-toolchain) selects Lean **4.35.0**. The [Lake manifest](lake-manifest.json) pins [Mathlib at `56a0058`](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) and all transitive packages.

```bash
lake exe cache get
lake build EndpointFN Examples
lake env lean scripts/CheckAxioms.lean
lake env leanchecker --verbose EndpointFN Examples
```

The first command fetches Mathlib’s precompiled cache and can be skipped when dependencies are already built. To build only the main library, run `lake build EndpointFN`. The two checks above require both targets.

The [axiom audit](scripts/CheckAxioms.lean) checks the inventory of 294 library modules and five example modules, including their private declarations. It rejects unsafe or partial declarations, project axioms and any dependency on an axiom outside `propext`, `Classical.choice` and `Quot.sound`. The library and examples have no admitted proofs. Lean’s `leanchecker` replays each project module against its imports using the Lean kernel.

To inspect the main results in a Lean file, try

```lean
import EndpointFN

#check EndpointFN.endpoint_family
#check EndpointFN.singular_profile_test
#check EndpointFN.Analysis.S4_radial_criterion
#print axioms EndpointFN.pointwise_critical
```

## PALOMAR comparison

[Challenge.lean](Challenge.lean) imports only Mathlib. It gives 24 definitions and
21 theorem statements in `EndpointFN.Palomar`. Each theorem ends in a deliberate
`sorry`. [Solution.lean](Solution.lean) uses the same definitions and statements
and supplies the proofs from `EndpointFN`. Import the two comparison modules in
separate Lean sessions because they declare the same names.

The [configuration](comparator.json) selects all 21 results, beginning with
`EndpointFN.Palomar.endpoint_family`. They comprise the 13 results in
[From the paper to Lean](#from-the-paper-to-lean), the shared choice of constants and seven supporting results. The
[metadata](formalization.yaml) maps each name to its original proof and records
the scope, authorship, automation and review. The eight-dimensional application
and the counterexamples remain available in the library and examples.

| Supporting statements | Original proofs |
| --- | --- |
| Changing the source on a null set and the zero-data equivalence | [`V3_ae_invariance`](EndpointFN/Foundation/Viscosity.lean), [`V3_zero_equivalence`](EndpointFN/Foundation/ZeroEquation.lean) |
| The two pointwise estimates on open balls | [`Intro_ball_log`, `Intro_ball_critical`](EndpointFN/Endpoint/Pointwise.lean) |
| The two localized gradient estimates | [`D3_local_log`, `D3_local_critical`](EndpointFN/Endpoint/Localized.lean) |
| The corrected integrability test for the scalar profile | [`S4_radial_criterion`](EndpointFN/Analysis/Radial.lean) |

After the library build, check the comparison files separately. Only the first
command should report the 21 placeholder warnings.

```bash
lake build Challenge
lake --wfail build Solution
ruby scripts/check-palomar.rb --lean
```

The [consistency check](scripts/check-palomar.rb) uses Ruby's standard library.
Run it without `--lean` for a source and metadata check before building. With
`--lean` it also checks definition equality and the axiom dependencies of all
21 proofs. On Linux with working bubblewrap user namespaces, run
`lake comparator --config comparator.json` for the sandboxed comparison and
Lean kernel replay. The manual [verification workflow](.github/workflows/palomar.yml)
also invokes con-ron and NanoDa through a temporary copy of the configuration.
The workflows check this repository. Their badges do not indicate registration.

## From the paper to Lean

[`EndpointFN.lean`](EndpointFN.lean) imports the full library. [`EndpointFN/Frozen`](EndpointFN/Frozen) contains 24 definitions and 14 result statements in namespace `EndpointFN`. These comprise 11 named results, two quantitative remarks and the joint theorem. The proofs pass through [`Providers`](EndpointFN/Providers) to the underlying estimates.

| Paper | Lean declaration |
| --- | --- |
| Definitions 2.1 and 4.3 | [`elliptic`](EndpointFN/Frozen/Elliptic.lean), [`is_modulus`](EndpointFN/Frozen/IsModulus.lean), [`modulusSeminorm`](EndpointFN/Frozen/ModulusSeminorm.lean), [`c1_mod_loc`](EndpointFN/Frozen/C1ModLoc.lean) |
| Theorem 2.2 | [`homogeneous_estimate`](EndpointFN/Frozen/HomogeneousEstimate.lean) |
| Lemmas 3.1 and 3.2 | [`homogeneous_replacement`](EndpointFN/Frozen/HomogeneousReplacement.lean), [`two_scale`](EndpointFN/Frozen/TwoScale.lean) |
| Theorem 4.1 and Remark 4.2 | [`pointwise_log`](EndpointFN/Frozen/PointwiseLog.lean), [`class_pointwise_log`](EndpointFN/Frozen/ClassPointwiseLog.lean) |
| Lemma 4.4 and Corollary 4.5 | [`gradient_of_expansions`](EndpointFN/Frozen/GradientOfExpansions.lean), [`interior_gradient_log`](EndpointFN/Frozen/InteriorGradientLog.lean) |
| Theorem 5.1 and Remark 5.2 | [`pointwise_critical`](EndpointFN/Frozen/PointwiseCritical.lean), [`class_pointwise_critical`](EndpointFN/Frozen/ClassPointwiseCritical.lean) |
| Corollary 5.3 | [`interior_gradient_critical`](EndpointFN/Frozen/InteriorGradientCritical.lean) |
| Theorems 6.1 and 6.2 | [`campanato_log`](EndpointFN/Frozen/CampanatoLog.lean), [`campanato_critical`](EndpointFN/Frozen/CampanatoCritical.lean) |
| Proposition 7.1 | [`singular_profile_test`](EndpointFN/Frozen/SingularProfileTest.lean) |

[Foundation](EndpointFN/Foundation) develops the viscosity, comparison, Dirichlet and regularity arguments using Mathlib and the [credited adaptations](NOTICE.md). [Analysis](EndpointFN/Analysis) and [Endpoint](EndpointFN/Endpoint) carry out the scale iterations and gradient estimates. [Profile](EndpointFN/Profile) and [Cartan](EndpointFN/Cartan) treat the singular profiles, including [a concrete eight-dimensional application](EndpointFN/Cartan/Application.lean).

The [blueprint](docs/blueprint.pdf) explains the arguments and maps all 42 numbered displays. Its [LaTeX source](docs/blueprint.tex) is self-contained. Download [`dependencies.html`](docs/dependencies.html) and open it locally to explore the proof dependencies offline. The graph describes mathematical steps. Entries marked *Related* point to the closest Lean results for steps without a separate matching declaration.

## Errata and deviations

The [formalization note](docs/ERRATA-AND-DEVIATIONS.md) records **2 errata and 9 grouped deviations** for [arXiv:2609.16326v1](https://arxiv.org/abs/2609.16326v1). The submitted paper is unchanged. Neither correction changes the endpoint estimates in §§4–5.

1. Proposition 7.1 uses a nonnegative radial multiplier. A [negative constant in dimension eight](Examples/NegativeMultiplier.lean) disproves the unrestricted version. Both logarithmic families remain covered.
2. For the scalar majorant following Proposition 7.1, the [radial criterion](EndpointFN/Analysis/Radial.lean) admits equality $p(1-\alpha)=n$ precisely when $p(m-1)\lt -1$. The [boundary examples](Examples/Counterexample.lean) show both outcomes.

The [cone lower bound](EndpointFN/Profile/SourceCone.lean) treats the actual source. It yields weak nonmembership for $m\gt 1$ and strong nonmembership at $m=1$. The formalization also gives [localized gradient estimates](EndpointFN/Endpoint/Localized.lean). The [scope note](docs/ERRATA-AND-DEVIATIONS.md#scope) distinguishes theorems from the paper’s illustrations and sharpness discussion.

## Citation and license

Please cite the paper above when using its results. The authors submitted [arXiv:2609.16326](https://arxiv.org/abs/2609.16326) on 14 September 2026. [Citation metadata](CITATION.cff) includes the preferred reference.

The [Apache License 2.0](LICENSE) covers the original repository code and documentation. The paper remains separate. Third-party materials retain their own licenses and notices, as detailed in [NOTICE.md](NOTICE.md).
