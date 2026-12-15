# Errata and deviations

This note accompanies the Lean formalization of Aelson Sobral and Eduardo V. Teixeira, [*Endpoint Differentiability Moduli for Fully Nonlinear Elliptic Equations*](https://arxiv.org/abs/2609.16326). Page and result numbers refer to [arXiv:2609.16326v1](https://arxiv.org/html/2609.16326v1). The submission remains unchanged. We count a mathematical assertion that fails on the stated reading as an erratum. Conventions, stronger conclusions and extra arguments for true assertions count as deviations. We group related occurrences and omit editorial details. Neither erratum affects the estimates of Theorems 4.1 and 5.1 or Corollaries 4.5 and 5.3. Their proofs use only `propext`, `Classical.choice` and `Quot.sound` as axioms.

| Source | Errata | Deviations |
| --- | ---: | ---: |
| arXiv:2609.16326v1 | 2 | 9 |

## Endpoint Differentiability Moduli

| Entry | Location | Issue or choice | Lean declaration |
| --- | --- | --- | --- |
| Erratum 1 | Proposition 7.1 | Sign of a general radial multiplier | `singular_profile_test` |
| Erratum 2 | After Proposition 7.1 | Equality in the power test | `S4_radial_criterion` |
| Deviation 1 | Proposition 7.1 | Lower bound for the actual source | `source_cone` |
| Deviation 2 | Proposition 7.1 | Deterioration at the origin | `log_extension` |
| Deviation 3 | Theorem 2.2 and applications | One pair of constants | `endpoint_family` |
| Deviation 4 | §§3–5 | Finite exponents | `two_scale` |
| Deviation 5 | §§2–5 | Viscosity tests at zero data | `V3_zero_equivalence` |
| Deviation 6 | Definition 4.3 and Lemma 4.4 | Domains and moduli | `gradient_of_expansions` |
| Deviation 7 | Theorems 4.1 and 5.1 | Centers and open balls | `Intro_ball_log`, `Intro_ball_critical` |
| Deviation 8 | Corollaries 4.5 and 5.3 | Local estimates | `D3_local_log`, `D3_local_critical` |
| Deviation 9 | Remarks 4.2 and 5.2 | Quantitative subclass estimates | `class_pointwise_log`, `class_pointwise_critical` |

### Errata

1. **Proposition 7.1, pp. 21–22.** The general radial estimate needs a sign hypothesis if the multiplier is otherwise unrestricted. For $u(x)=h(x)\varphi(|x|)$, the proof uses $F(\varphi D^2h)=\varphi F(D^2h)=0$. Positive homogeneity gives this identity for positive multipliers and also at zero, since $F(0)=2F(0)$. It leaves negative multipliers unresolved. The first clause of [`singular_profile_test`](../EndpointFN/Frozen/SingularProfileTest.lean) takes $\varphi\in C^2((0,1))$ with $\varphi\geq 0$ there. The bound holds for $0\lt |x|\lt\delta$ in the unit ball with $C,\delta\gt 0$ allowed to depend on $\varphi$. Both logarithmic families satisfy these conditions for every real power. See [`radial_product_estimate`](../EndpointFN/Profile/RadialProduct.lean).

   **Counterexample.** Take $\varphi\equiv -1$, $n=8$ and $\alpha=1/2$. Let $E$ identify $\mathbb R^8$ isometrically with the space of traceless Hermitian $3\times 3$ matrices with the real trace inner product. For $x\ne 0$ put

   $$q(x)=|x|^{3/2},\qquad h_0(x)=\frac{\mathrm{Re}\,\mathrm{tr}((Ex)^3)}{3q(x)},\qquad h(x)=h_0(x)+\frac{q(x)}{128}.$$

   The construction [`perturbed_solution`](../Examples/Perturbation.lean) gives a positively homogeneous uniformly elliptic $F$ for which $F(H(x))=0$ whenever $x\ne 0$, where $H=D^2h$. The key estimate is quantitative. For unit $u,v$, $a,b\geq 0$ and $d=|au-bv|$, [`candidate_separation`](../EndpointFN/Cartan/Separation.lean) gives a unit direction in which $aD^2h_0(u)-bD^2h_0(v)$ has quadratic form at least $d/16$. At a unit $u$, $D^2q(u)=3I/2-3uu^\top/4$. The corresponding difference for $q$ has absolute quadratic form at most $3d$ on unit vectors, using $|a-b|\leq d$ and $\min(a,b)|u-v|\leq d$. This leaves at least $5d/128$ after perturbation. Smoothness on the sphere gives a Lipschitz trace. Homogeneity and [`exists_elliptic_for_hessian`](../EndpointFN/Cartan/Operator.lean) then give the operator.

   Since $h_0$ is odd, $H(-x)+H(x)=D^2q(x)/64$ is positive definite. Ellipticity gives $F(-H(x))\lt F(H(-x))=0$. Both derivatives of $\varphi$ vanish, so the proposed upper bound is zero. [`SignedExample.negative_constant_fails`](../Examples/NegativeMultiplier.lean) proves failure on every punctured neighborhood of zero.

2. **Scalar integrability test following Proposition 7.1, pp. 22–23.** Write $r=|x|$ and $L(r)=1+\log(1/r)$. The text states that $r^{\alpha-1}L(r)^{m-1}\in L^p$ requires $p(1-\alpha)\lt n$. As a general necessity for real $m$, this misses a logarithmic boundary case. For $n\geq 2$, $0\lt\alpha\lt 1$ and finite $p\gt 0$, [`S4_radial_criterion`](../EndpointFN/Analysis/Radial.lean) proves that strong membership near zero holds exactly when

   $$p(1-\alpha)\lt n\qquad\text{or}\qquad p(1-\alpha)=n\ \text{ and }\ p(m-1)\lt -1.$$

   **Counterexample.** The substitution $t=L(r)$ reduces the radial integral, up to a positive factor, to the tail integral of $e^{(p(1-\alpha)-n)t}t^{p(m-1)}$. For $n=2$, $\alpha=1/2$ and $p=4$ the power threshold is an equality. Taking $m=1/2$ gives the convergent tail $t^{-2}$. Taking $m=3/4$ gives the divergent tail $t^{-1}$. See [`memLp_at_power_equality` and `not_memLp_at_log_equality`](../Examples/Counterexample.lean).

   The strict regime $p(1-\alpha)\gt n$ is unaffected, and the stated necessity holds for $m\geq 1$. This correction concerns a scalar majorant outside the proposition. Divergence of an upper bound alone cannot prove nonmembership for the actual source.

### Deviations

1. **Proposition 7.1, critical weak integrability.** Write $p_\alpha=n/(1-\alpha)$ and $g=F(D^2(hL^m))$. The weak membership at $m=1$ and weak failure for $m\gt 1$ both hold for $g$ itself. Lean also proves failure of strong membership at $m=1$. The upper estimate suffices for the positive assertion. For both failures, [`source_cone`](../EndpointFN/Profile/SourceCone.lean) supplies a matching lower bound on a fixed cone.

   Choose a unit vector $e$ maximizing $|h(e/2)|$ and write $\sigma=\mathrm{sign}(h(e/2))$. For $m\geq 1$, $x=rd$ and $|d|=|z|=1$, set $s=d\cdot z$ and $t=(m-1)/L(r)$. By [`log_correction`](../EndpointFN/Profile/LogCorrection.lean), the quadratic form of $D^2(hL^m)-L^mD^2h$ in direction $z$, divided by $m2^{1+\alpha}r^{\alpha-1}L^{m-1}$, is

   $$-Dh(d/2)[z]s+h(d/2)((2+t)s^2-1).$$

   At $d=e,t=0$, multiplication by $-\sigma$ gives $|h(e/2)|(1+2\alpha s^2)$ by tangential stationarity and Euler’s identity. Compactness gives uniform definiteness for nearby $d$ and small $r$. Ellipticity gives $|g|\geq c r^{\alpha-1}L(r)^{m-1}$ there.

   For small $\rho\gt 0$ the cone contains a ball of radius $q\rho$ centered at $\rho e/2$, for fixed $q\gt 0$, on which $|g|\gt t_\rho=c\rho^{\alpha-1}L(\rho)^{m-1}$. Its volume times $t_\rho^{p_\alpha}$ is a positive constant times $L(\rho)^{p_\alpha(m-1)}$, which diverges for $m\gt 1$. For $m=1$, the volumes tend to zero while the integrals of $|g|^{p_\alpha}$ on the balls stay bounded below by a positive constant, contradicting strong integrability. See [`profile_cone_levels`](../EndpointFN/Profile/ConeLevels.lean) and [`profile_cone_not_memLp` and `profile_cone_unbounded`](../EndpointFN/Profile/ConeFailure.lean).

2. **Proposition 7.1, deterioration at the origin.** Put $\ell=\log L$ and $w=h\ell^m$. Both equations in [`singular_profile_test`](../EndpointFN/Frozen/SingularProfileTest.lean) are classical on $B_1\setminus\{0\}$. Local integrability tests include compact neighborhoods of zero in $B_1$. The log-log source belongs locally to strong $L^{p_\alpha}$ for every real $m$. For $m\gt 0$, [`log_extension`](../EndpointFN/Profile/LogExtension.lean) shows that the extension by $w(0)=0$ has $Dw(0)=0$ and $\limsup_{x\to 0}|w(x)|/|x|^{1+\alpha}=+\infty$. A ray on which $h$ is nonzero witnesses the latter assertion. No equation is imposed at zero. A nontrivial profile is constructed separately for $\alpha=1/2$, $n=8$, $p_\alpha=16$ in [`singular_profile_in_eight_dimensions`](../EndpointFN/Cartan/Application.lean).

3. **Introduction and Theorem 2.2.** The introduction discusses the best possible exponent. [`endpoint_family`](../EndpointFN/Frozen/EndpointFamily.lean) chooses an admissible pair $(\alpha_H,C_H)$ for local regularity and affine decay from $n,\lambda,\Lambda$ before any operator, solution or $p$. The same pair serves in 2.2, 3.2, 4.1, 4.5, 5.1 and 5.3. Lean makes no optimality or attainment claim.

4. **Lemmas 3.1–3.2 and §§4–5.** Lemma 3.2 uses Lemma 3.1 without repeating its exponent range. [`homogeneous_replacement`](../EndpointFN/Frozen/HomogeneousReplacement.lean) and [`two_scale`](../EndpointFN/Frozen/TwoScale.lean) take finite $p\geq n$, including $p=n$. With $a=\alpha_H$ or $\alpha_*$ and $\sigma_p=1-n/p$, the pointwise estimates use $a\lt\sigma_p$ in §4 and $a=\sigma_p$ in §5. Both imply $p\gt n$. Lemma 4.4 is independent of $p$. The profile exponent in 7.1 uses its own $\alpha$. The formalization makes no viscosity assertion for $p=\infty$.

5. **Section 2 and Lemma 3.1.** The paper specifies the $L^p$ convention for nonzero data. Lean requires continuous solutions. For [`homogeneous_solution`](../EndpointFN/Frozen/HomogeneousSolution.lean), a local maximum of $h-\psi$ with a $C^2$ test requires $G(D^2\psi)\geq 0$, and a minimum requires $G(D^2\psi)\leq 0$. For [`lp_solution`](../EndpointFN/Frozen/LpSolution.lean), including zero data, use continuous local $W^{2,p}$ [tests](../EndpointFN/Frozen/SobolevTest.lean) on any open subset, with symmetric weak Hessian $H$. For $\varepsilon\gt 0$, $F(H)\leq f-\varepsilon$ almost everywhere there excludes a local maximum of $u-\psi$, and $F(H)\geq f+\varepsilon$ excludes a minimum. [`V3_ae_invariance`](../EndpointFN/Foundation/Viscosity.lean) proves invariance under changes of the data on a null set. [`V3_zero_equivalence`](../EndpointFN/Foundation/ZeroEquation.lean) proves equivalence of the two conventions at zero data for the normalized family and $n\leq p\lt\infty$.

6. **Definition 4.3 and Lemma 4.4.** For open $\Omega$, [`inside`](../EndpointFN/Frozen/Inside.lean) means that $\overline K$ is compact and contained in $\Omega$. The set $K$ may be empty, disconnected or nonopen. [`is_modulus`](../EndpointFN/Frozen/IsModulus.lean) retains continuity, monotonicity, vanishing at zero and strict positivity at positive radii. No concavity is required. The interval extends to the diameter of $\Omega$ for local regularity, hence includes every finite nonnegative radius when the diameter is infinite. The supremum over no distinct pairs is zero. [`gradient_of_expansions`](../EndpointFN/Frozen/GradientOfExpansions.lean) retains the ambient essential bound and one slope per center at all prescribed radii. Local $C^{1,\omega}$ membership itself imposes no global bound.

7. **Theorems 4.1 and 5.1.** The formulas apply throughout the ball. [`pointwise_log`](../EndpointFN/Frozen/PointwiseLog.lean) and [`pointwise_critical`](../EndpointFN/Frozen/PointwiseCritical.lean) give the actual derivative and zero error at the center, evaluating the logarithmic weight only at positive distances. [`Intro_ball_log` and `Intro_ball_critical`](../EndpointFN/Endpoint/Pointwise.lean) also give (1.2) and (1.3) on every open ball of radius $0\lt s\leq R$ with the same Taylor plane.

8. **Corollaries 4.5 and 5.3.** The global norms in [`interior_gradient_log`](../EndpointFN/Frozen/InteriorGradientLog.lean) and [`interior_gradient_critical`](../EndpointFN/Frozen/InteriorGradientCritical.lean) may give an infinite bound when $u$ is unbounded. Differentiability still holds throughout $\Omega$. Put

   $$\rho=\min(1,\mathrm{dist}(K,\partial\Omega)/4),\qquad D=\mathrm{diam}(K)+2\rho,\qquad W=\bigcup_{y\in K} B_{2\rho}(y).$$

   An empty distance infimum is infinite. [`D3_local_log` and `D3_local_critical`](../EndpointFN/Endpoint/Localized.lean) prove finite bounds with both norms taken on $W$, retaining the hypothesis $f\in L^p(\Omega)$. At $d=|x-z|\gt 0$ the factors remain $d^{\alpha_H}(1+\log(D/d))^m$ and $d^{\alpha_H}\exp(A\sqrt{1+\log(D/d)})$, respectively. Constant dependencies are unchanged, including $\rho^{-1}$. Monotonicity of the norms gives the global versions.

9. **Remarks 4.2 and 5.2.** The quantitative results are implications for subclasses of the normalized family. They assume affine decay with a single $0\lt\alpha_*\lt 1$ and $C_*\geq 1$ for all bounded ordinary homogeneous solutions on $B_1$ and all $0\lt r\lt 1$. [`class_pointwise_log`](../EndpointFN/Frozen/ClassPointwiseLog.lean) uses $\alpha_*\lt\sigma_p$, $1\lt Q\leq(1+\sigma_p)/(1+\alpha_*)$, $m\gt 0$, $C_*Q^{-m}\lt 1$. [`class_pointwise_critical`](../EndpointFN/Frozen/ClassPointwiseCritical.lean) uses $\alpha_*=\sigma_p$, $A\gt 2(1+\alpha_*)$, $C_*e^{-A}\lt 1$. Each conclusion uses $\alpha_*$ throughout, including in $\Theta_R$. The estimate constant is chosen before the class and operator. Neither closure under scaling nor positive homogeneity is required. These are pointwise conclusions.

## Proof routes

- **Sections 2–3.** The proofs establish homogeneous regularity, viscosity comparison for differences, the Aleksandrov–Bakelman–Pucci estimate and Dirichlet existence. Lemma 3.1 compares given functions with common boundary values. [`exists_scaled_replacement`](../EndpointFN/Foundation/ScaledReplacement.lean) supplies a replacement for Lemma 3.2. For a replacement solving the equation with $G(X)=r^2 F(X/r^2)$, dividing its amplitude by $r^2$ gives a solution for $F$. Affine excess and the supremum norm scale together. This preserves the coefficient $C_*$ in the subclass estimates.
- **Sections 4–5.** [`affine_of_excess_eq_zero`](../EndpointFN/Analysis/Affine.lean) uses closedness of the finite-dimensional affine space. Open-ball bounds at the limiting distance follow by taking limits from larger radii. To compare slopes at distance $d$, one tests the two planes at the midpoint shifted by $\pm(d/4)e$ along a unit direction $e$. For a single plane, continuity of the affine function transfers its essential bound to a pointwise bound inside the ball. Opposite points at radius $R_0/2$ suffice, so no boundary value at $y+R_0 e$ is needed. See [`norm_sub_le_of_expands_at`](../EndpointFN/Analysis/Gradient.lean) and [`norm_le_of_expands_at`](../EndpointFN/Analysis/GradientGlobal.lean).
- **Interior estimates.** The pointwise estimate uses radius $\rho$ with data controlled on $W$. The proof uses a nondecreasing envelope of each gauge extended by zero. [`norm_sub_gradient_le_of_interior_expansions`](../EndpointFN/Endpoint/InteriorExpansion.lean) separates $d\leq\rho$ and $d\gt\rho$. The final estimates retain the original gauges.
- **Sections 4–6.** [`iterate_weighted`](../EndpointFN/Analysis/Iteration.lean) handles both recurrences. At equal radii the bound follows from nonnegativity and $C_0\geq 1$. The strict recurrence is applied only to different radii.

## Scope

Remark 6.3 describes Theorems 6.1 and 6.2. The formalization makes no separate claim of a universal obstruction to every finite logarithmic correction, optimality of the exponent, sharpness in the strict regime or general impossibility for actual sources. The weak scaling illustration, three analytic models and power-gain example in §7 are outside the theorem list. The paper contains no numerical experiment.

## Reference sources

The [paper](https://arxiv.org/abs/2609.16326) is the sole source of the statements compared here. The [dependency manifest](../lake-manifest.json) pins Mathlib and its dependencies. The [supplement](../Examples.lean) contains the proofs of the signed counterexample and the scalar boundary cases.
