# Proof sources and acknowledgments

The mathematical source is Aelson Sobral and Eduardo V. Teixeira, [*Endpoint Differentiability Moduli for Fully Nonlinear Elliptic Equations*](https://arxiv.org/abs/2609.16326). The [Apache License 2.0](LICENSE) covers the original repository code and documentation. The paper is separate.

## Alexandrov’s theorem

Copyright © 2026 Behrooz Moosavi. The proof of almost-everywhere second-order differentiability of convex functions adapts [the Plaplacian library, version 1.3](https://github.com/BehroozMoosavi/tugofwar_formalization/tree/94c4126a1080ccd50ab845e25a6da8dab25a31b3/Plaplacian), under Apache 2.0.

In [EndpointFN/Foundation](EndpointFN/Foundation), `AlexandrovFoundation` selects declarations from `Average`, `Jets`, `IshiiFoundations`, `FormCompact` and `PenaltyP`. The eight modules `ConvexBasics`, `Prox`, `Subgrad`, `NullImage`, `GoodSet`, `SubgradApprox`, `RiemannTaylor` and `Alexandrov` retain their upstream names. The adaptation keeps the `PLaplacian` namespace, narrows imports and the selection of results, makes set images explicit and simplifies several arithmetic proofs.

## Elliptic estimates and calculus

Copyright © 2026 PDEAtlas Team. The following modules in [EndpointFN/Foundation](EndpointFN/Foundation) adapt arguments from [PDEAtlas at revision 5300436](https://github.com/lean-dojo/PDEAtlas/tree/5300436219a68f880bcf0f57e45d7e4ad179e660/PDE) under Apache 2.0.

| Modules | Adaptation |
| --- | --- |
| `SmoothExpansion`, `ContactDeterminant` | Riesz representation for the gradient and the eigenvalue product bound in the project’s Hessian convention |
| `GaussianBarrier`, `GaussianHessian` | Radial barriers and second derivative calculations for the Pucci operators |
| `CubeGeometry`, `SubboxMeasureGrowth`, `SublevelMeasureComplement`, `SuperlevelDecay` | Euclidean boxes, covering and measure estimates with a general starting threshold |
| `PucciScaledSublevel`, `RangeGain` | Affine volume transport and the cube density iteration for viscosity inequalities |

The [upstream notice](licenses/PDEAtlas-NOTICE.txt) identifies 42 modules that PDEAtlas distributes by separate permission. None of those modules is included here.

## Earlier formalizations

The project also adapts proofs developed for related regularity problems. The normalized kernels in `Mollification`, reflected tests in `MollificationDeriv`, translation estimates in `MollificationLp` and nested intervals in `HolderIteration` come from earlier work on degenerate elliptic equations. `ClassicalContact` and `Hessian` extend arguments about restrictions to lines and Hessian matrices from dimension four to arbitrary finite dimension.

## Dependencies

[Lean](lean-toolchain) and the packages in the [Lake manifest](lake-manifest.json) are obtained separately. Mathlib, Batteries, Qq, Aesop, ProofWidgets, importGraph, LeanSearchClient and Plausible use Apache 2.0. The Lean CLI package uses the MIT license.
