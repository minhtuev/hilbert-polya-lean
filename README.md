# Hilbert–Pólya operators in Lean 4

This repository accompanies three papers by Minh-Tue Vo. It separates the construction of operators from the arithmetic input used to identify their spectra. The Jacobi development defines the operators and proves the conditional spectral comparison. The banded and modular developments verify selected steps and implications for supplied data.

| Development | Mathlib-only files | Applied files | Main boundary |
| --- | ---: | ---: | --- |
| [Prime Jacobi](https://hexagonmath.org/2612.07052v1) | 58 | 5 | The spectral comparison takes a prime-sum estimate. The application imports it. |
| [Banded prime Hamiltonian](https://hexagonmath.org/2612.07477v1) | 17 | 1 | Unbounded chiral Hamiltonian, all-time radius-4 dynamics and infinite brickwork are formalized; `zetaBandSeed` is `Level`-indexed (intrinsic prime-only Tarski-QE selection remains on paper). |
| [Modular endpoint](https://hexagonmath.org/2612.07064v2) | 14 | 1 | Real-ray decay, Hardy model space, and unbounded normal endpoint $N = H + iC$ with true two-sided resolvents are formalized; automorphic unfolding and `eigUnitary` derivation remain on paper. |
| **Total** | **89** | **7** | **96 source files**, including the frozen specification. |

The verified **v3.2.0** Lean source commit is [741e7e6](https://github.com/minhtuev/hilbert-polya-lean/commit/741e7e68b8fe5253da3b7e536ba73edc261a37e2) (the seven unchanged `Applied/*.lean` modules retain their [v3.1.0](https://github.com/minhtuev/hilbert-polya-lean/tree/v3.1.0) compilation receipts at [01ba540](https://github.com/minhtuev/hilbert-polya-lean/commit/01ba5404c3c774b57f16cdaa35344ea9e63ffd41)). The [concept DOI](https://doi.org/10.5281/zenodo.25677018) identifies the project across versions. The [version DOI ending in 019](https://doi.org/10.5281/zenodo.25677019) identifies the **v3.0.0** deposit.

**Start with** the [verification guide](VERIFICATION.md), [paper-to-Lean map](paper_lean_map.json) and [receipt index](verification/README.md). The map lists fully qualified declarations, their source modules and the scope of each result. Section and theorem numbers refer to the linked papers.

## 1. Prime Jacobi operators

The [compact operator](HilbertPolya/PrimeJacobi/CompactOperator.lean) and [Hamiltonian](HilbertPolya/PrimeJacobi/Hamiltonian.lean) are defined without a list of zeros. The prime-side formulas determine the moments. A capped continued fraction gives a Jacobi matrix, and threshold subspaces of a pinched seed recover geometric multiplicities. The zero-pivot rule is a fallback. The formal continued fraction identity requires a nonzero pivot.

| Paper result | Where to look | Scope |
| --- | --- | --- |
| Sections 2.1–2.4 | `primeJacobiG`, `primeJacobiF`, `primeJacobiMoment`, `cfPivot`, `cappedB`, `primeJacobiB`, `gradedX` | `commutatorAvg` has a fallback to zero. The paper proves unconditional pinching uniqueness and reduction by the grades. |
| Proposition 2.2 | [Pair](HilbertPolya/DirectSpectrum/Pair.lean), [Shifts](HilbertPolya/DirectSpectrum/Shifts.lean), `compact_properties`, `inverse_properties`, `inverse_identities`, `prime_pair` | For arbitrary real input, the core includes compactness, self-adjointness and injectivity of $K$, self-adjointness of $H$, compact shifted resolvents and both inverse identities. The paper supplies trace estimates, positivity of $K$ and separability. |
| Proposition 3.3 | [PrimeRamp](HilbertPolya/PrimeEstimate/PrimeRamp.lean), [Assembly](HilbertPolya/PrimeEstimate/Assembly.lean), [Levels](HilbertPolya/DirectSpectrum/Levels.lean) | `rh_of_estimate` proves the implication from the window estimate to RH. The reverse implication is proved on paper. |
| Sections 4–5 and Theorem 1.1 | [CompactTheorem](HilbertPolya/DirectSpectrum/CompactTheorem.lean), [SignedTheorem](HilbertPolya/DirectSpectrum/SignedTheorem.lean) | Under `PrimeSumEstimate`, `compact_statement`, `witnessed`, `both_forms` and `resolvent_pair` identify the operators in graded coordinates. |
| Corollary 1.2 | [PrimeEstimateFromRH](Applied/PrimeEstimateFromRH.lean), [CompactApplied](Applied/CompactApplied.lean), [SignedApplied](Applied/SignedApplied.lean), [Solution](Applied/Solution.lean) | `projected_estimate` gets the prime-sum input from the compiled arithmetic library. `Solution.exists_hilbertPolyaCompact` separately proves the exact type of the compact target. |
| Section 6 | Paper only | Scalar resolvent, finite-section and determinant converses. |

The specification [Challenge.lean at line 77](Challenge.lean#L77) retains one open `sorry`. The separate proof uses the type of that declaration. The signed proof uses [IsHilbertPolyaUnboundedStrip](HilbertPolya/Analytic/WeilExplicitFormula.lean#L752-L762), whose multiplicity clause gives zero outside the nontrivial zeros. The original unguarded clause would count trivial zeros as well.

**Arithmetic premise.** In the Jacobi and banded papers, (P) asks for a one-sided bound on arbitrarily late intervals $[Y,Y^{3/2}]$. The Lean window uses $1/2+9\varepsilon$ for all sufficiently small $\varepsilon>0$. Rescaling $\varepsilon$ gives the paper's $1/2+\varepsilon$. Taking the initial cutoff to be the maximum of 1 and any requested lower bound makes the lower-cutoff conventions equivalent. The input is the window itself. [RHBridge](Applied/RHBridge.lean) is the only module here that imports the upstream `Development` modules directly.

## 2. Banded prime Hamiltonian

[ConcreteBandedOperator](PrimeHamiltonian/ConcreteBandedOperator.lean) assumes a `BandedStageSequence`. Its stages are positive self-adjoint maps with a common norm bound below one, summable increments and zero matrix elements of every power beyond lattice distance four. These conditions pass to the norm limit $X$. The proof gives bounded identities

$$
\Gamma R+R\Gamma=0,\qquad K(I+R^2/4)=R^2.
$$

The operation `bandedHamiltonian` defines a partial-map inverse. [UnboundedChiralHamiltonian](PrimeHamiltonian/UnboundedChiralHamiltonian.lean) strengthens `BandedStageSequence` to `InjectiveCompactBandedStageSequence` (ruling out zero and $I/2$ stages via decaying column bounds and injectivity) and proves genuine unbounded self-adjointness of $H = R^{-1}$, dense domain, exact two-sided `Paired H K`, compact shifted resolvents, pure-point real discrete spectrum, and chiral $\pm z$ eigenspace symmetry. [DynamicalConfinement](PrimeHamiltonian/DynamicalConfinement.lean) proves radius-four confinement of $K_0$ and $Q$ via 9-site reducing subspaces and exact all-time unitary Schrödinger evolution $\psi_j(t) = e^{-i t H}(e_j, 0)$ confined to lattice distance four for all $t \in \mathbb{R}$. [BandedPrimeRealization](PrimeHamiltonian/BandedPrimeRealization.lean) constructs the infinite two-layer $\pi/4$ brickwork unitary $U = U_e U_o$, proves a genuinely non-diagonal witness (`brickworkRvmSeed_nondiagonal`, commuting spectral cuts with cut leakage $\ge 1/4$ at every even cut $2k+2$), proves the direct `PrimeRampWindow` conditional chain, and gives a conditional bandwidth-$\le 4$ all-time confined zeta-zero realization `banded_zeta_realization_of_estimate` (whose seed `zetaBandSeed h` is `Level`-indexed, not prime-built and not `#hp_natural`).

| Paper result | Formal components | Boundary |
| --- | --- | --- |
| Sections 2–3 | [NewtonPeeling](PrimeHamiltonian/NewtonPeeling.lean), [SpectralEquivalences](PrimeHamiltonian/SpectralEquivalences.lean) | Algebraic peeling, translation and Hausdorff differences. Entireness and the analytic positivity argument remain on paper. |
| Section 4 | [RotationStencil](PrimeHamiltonian/RotationStencil.lean), [JacksonSeparation](PrimeHamiltonian/JacksonSeparation.lean), [FiniteProgram](PrimeHamiltonian/FiniteProgram.lean), [BandedPrimeRealization](PrimeHamiltonian/BandedPrimeRealization.lean) | Finite rotations, Jackson estimates, infinite $\pi/4$ brickwork unitary $U = U_e U_o$, non-diagonal witness with cut leakage $\ge 1/4$, and `Level`-indexed conditional realization. Intrinsic prime-only Tarski-QE stage selection remains on paper. |
| Section 5 | [LimitOperator](PrimeHamiltonian/LimitOperator.lean), [SiteConfinement](PrimeHamiltonian/SiteConfinement.lean), [BandedAssembly](PrimeHamiltonian/BandedAssembly.lean), [PowersStormer](PrimeHamiltonian/PowersStormer.lean), [TauberianSmoothing](PrimeHamiltonian/TauberianSmoothing.lean), [UnboundedChiralHamiltonian](PrimeHamiltonian/UnboundedChiralHamiltonian.lean), [DynamicalConfinement](PrimeHamiltonian/DynamicalConfinement.lean) | Unbounded self-adjointness, compact resolvents, `Paired H K`, chiral symmetry, and all-time unitary Schrödinger radius-4 confinement. Trace-norm convergence of the paper's prime-selected stages remains on paper. |
| Sections 6–8 | [WaveTraceBridge](PrimeHamiltonian/WaveTraceBridge.lean), [WaveTraceConverse](PrimeHamiltonian/WaveTraceConverse.lean), [BandedPrimeRealization](PrimeHamiltonian/BandedPrimeRealization.lean) | Doubled algebra, finite cosine bound, finite Fejér witnesses, and direct `PrimeRampWindow` conditional chain. The wave-trace formula, strict Weil positivity and infinite-time converse remain paper results. |
| Appendix A | [FiniteGroupReduction](PrimeHamiltonian/FiniteGroupReduction.lean) | Three-twist identity, cancellation and exponent arithmetic, subject to the input estimates. |
| Arithmetic application | [PrimeHamiltonianApplied](Applied/PrimeHamiltonianApplied.lean) | Window estimate, RH and real-part explicit formula with nonnegativity for `IsCc2Test`. The stage statements keep their hypotheses. |

**Two different bounds.** In `primeRampWindow_of_one_sided_bound` and `conditional_chain_from_prime_bound`, `hP` assumes an eventual bound at every sufficiently large real argument. It implies the window. Some comments use the same name (P) for both hypotheses. The applied proof supplies the window directly.

## 3. Modular scattering endpoint

[ZetaScatteringInner](ModularEndpoint/ZetaScatteringInner.lean) and [ScatteringInnerProperties](ModularEndpoint/ScatteringInnerProperties.lean) define $\Theta(q)=\xi(q)/\xi(1+q)$, prove boundary norm one, functional inversion $\Theta(-q)\Theta(q) = 1$, explicit $O(R^{-1/2})$ real-ray decay $\Theta(R) \to 0$, unitary boundary multiplication $M_\Theta$ on $L^2(\mathbb{R})$, and open-strip zero identification. [HardyModelSpace](ModularEndpoint/HardyModelSpace.lean) constructs the concrete Lax–Phillips Hardy space $L^2(0,\infty)$, shift semigroups, reproducing kernels $k_a$, model space $\mathcal{M}_J = (\operatorname{ran} J)^\perp$, and proves `HasNullVectorsOnFiniteCodim` for the compressed shift adjoint (specialized to `modularTheta` for a supplied shift-commuting inner isometry $J$, and concretely witnessed by a nonzero pure-shift compression). [UnboundedNormalEndpoint](ModularEndpoint/UnboundedNormalEndpoint.lean) constructs the actual unbounded self-adjoint $H$ and normal endpoint $N = H + iC$ ($\operatorname{Dom} N^\dagger = \operatorname{Dom} N = \operatorname{Dom} H$, $\|N^\dagger x\| = \|N x\|$), true two-sided resolvents on $\{z : 1 \le |\operatorname{Im} z|\}$, sequential strong kernel exclusion $(-i t_n) R_N(i t_n) x \to x$, the exact equivalence $\operatorname{IsSelfAdjoint} N \iff C = 0 \iff \forall k, \operatorname{Re}\rho_k = 1/2$, the sharpened $e^{-u/2}$ wall under $C = 0$, and a genuinely unbounded concrete Hardy-model witness with `initialOnK ≠ 0`. Interior contractivity of $\Theta$, Paley–Wiener construction of $J$ for $\Theta$, automorphic Eisenstein unfolding, Uetake identification, and geometric derivation of `eigUnitary` remain paper arguments.

| Paper result | Formal components | Boundary |
| --- | --- | --- |
| Sections 2–3 | [ZetaScatteringInner](ModularEndpoint/ZetaScatteringInner.lean), [ScatteringInnerProperties](ModularEndpoint/ScatteringInnerProperties.lean), [HardyModelSpace](ModularEndpoint/HardyModelSpace.lean) | Boundary unitarity, $\Theta(-q)\Theta(q)=1$, real-ray decay $\Theta(R)\to 0$, concrete Hardy model space $\mathcal{M}_J$, and compressed-shift null sequences (taking $J$ as a hypothesis for `modularTheta`, concrete for pure shifts). Interior contractivity, Paley–Wiener $J$ construction, Eisenstein unfolding and Uetake equivalence remain on paper. |
| Section 5 | [Sylvester](ModularEndpoint/Sylvester.lean), [PolarTransport](ModularEndpoint/PolarTransport.lean) | Sylvester and polar transport estimates under the stated operator or coordinate hypotheses. |
| Sections 6–7 | [PolarInterpolation](ModularEndpoint/PolarInterpolation.lean), [BlockDecoupling](ModularEndpoint/BlockDecoupling.lean), [DuhamelConvergence](ModularEndpoint/DuhamelConvergence.lean), [DyadicPathAssembly](ModularEndpoint/DyadicPathAssembly.lean), [ObliqueProjection](ModularEndpoint/ObliqueProjection.lean) | Selected interpolation, block, convergence, projection and first-split results. |
| Theorem 1.1, Corollary 1.2 & Proposition 1.3 | [SpectralEndpoint](ModularEndpoint/SpectralEndpoint.lean), [EssentialWall](ModularEndpoint/EssentialWall.lean), [ModelSpaceBridge](ModularEndpoint/ModelSpaceBridge.lean), [UnboundedNormalEndpoint](ModularEndpoint/UnboundedNormalEndpoint.lean) | Unbounded normal endpoint $N = H + iC$ with true two-sided resolvents, sequential strong kernel exclusion, $\operatorname{IsSelfAdjoint} N \iff C = 0 \iff \operatorname{Re}\rho_k = 1/2$, $e^{-u}$ wall, sharpened $e^{-u/2}$ wall under $C = 0$, and an unbounded concrete witness. |
| Applied corollary | [ModularEndpointApplied](Applied/ModularEndpointApplied.lean) | For a supplied model whose labels are open-strip zeros, the defect vanishes, the rescaled endpoint is isometric for nonnegative time and the essential-norm lower bound holds for positive time. |

In `CoupledModularEndpointModel` and `UnboundedModularEndpointModel`, `eigUnitary`, `res_limit_diag`, `initialOnK`, and the strip labels `zeros` are **inputs**; the structures do not derive `initialOnK` from `dyadicRes 0` or constrain `zeros` to `riemannZeta`. Establishing the full zero set with multiplicities and deriving `eigUnitary` from the concrete dyadic polar-transport path remain paper arguments. The time-map comparison concerns damped evolution.

## How to check the archive

Run the following from the export root with Python 3.11 or newer. Both commands work offline.

```bash
python3 -B scripts/verify_export.py
python3 -B scripts/test_verify_export.py
```

The scanner checks names, import structure, configuration and archived hashes. It does not elaborate Lean. At commit [741e7e6](https://github.com/minhtuev/hilbert-polya-lean/commit/741e7e68b8fe5253da3b7e536ba73edc261a37e2), the [source build job](https://github.com/minhtuev/hilbert-polya-lean/actions/runs/52725028129/job/163180191989) reports success on all **89 Mathlib-only Tier 1 files** (with all 96 `#print axioms` audit assertions passing on `[propext, Classical.choice, Quot.sound]` and zero `sorryAx`). The [6-kernel comparator job](https://github.com/minhtuev/hilbert-polya-lean/actions/runs/52725030942/job/163180086112) reports acceptance by all six independent checkers (`lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`, `lean default`) across all four Tier 1 configurations, covering **80 selected theorem roots** whose local import union contains 74 Tier 1 modules. The configurations pair each module with itself, and proof dependency sets are narrower than module imports in general.

The archived [v3.1.0 90-module log](verification/v3.1.0/full_90mod_v31.log) records the unchanged seven Tier 2 `Applied/*.lean` compilations with precompiled upstream arithmetic imports. **Independent replay of the full applied import closure remains incomplete.** The [verification guide](VERIFICATION.md) gives the counts, the historical omissions and the limits of this evidence. **This repository does not contain an independent proof of RH.**

## Attribution and license

Minh-Tue Vo (`minhtuev@alum.mit.edu`) directed this work with assistance from Claude, Codex and Gemini in Lean proof drafting, review and verification packaging. See [CITATION.cff](CITATION.cff) for citation metadata. The software is licensed under the [Apache License, Version 2.0](LICENSE).
