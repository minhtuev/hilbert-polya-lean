# Hilbert–Pólya operators in Lean 4

This repository accompanies three papers by Minh-Tue Vo. It separates the construction of operators from the arithmetic input used to identify their spectra. The Jacobi development defines the operators and proves the conditional spectral comparison. The banded and modular developments verify selected steps and implications for supplied data.

| Development | Mathlib-only files | Applied files | Main boundary |
| --- | ---: | ---: | --- |
| [Prime Jacobi](https://hexagonmath.org/2612.07052v1) | 58 | 5 | The spectral comparison takes a prime-sum estimate. The application imports it. |
| [Banded prime Hamiltonian](https://hexagonmath.org/2612.07477v1) | 14 | 1 | The limit theorem takes a sequence of stages satisfying explicit conditions. |
| [Modular endpoint](https://hexagonmath.org/2612.07064v1) | 11 | 1 | The abstract model supplies a unitary diagonalization and the diagonal resolvent limit. |
| **Total** | **83** | **7** | **90 source files**, including the frozen specification. |

The [source tag v3.1.0](https://github.com/minhtuev/hilbert-polya-lean/tree/v3.1.0) points to [01ba540](https://github.com/minhtuev/hilbert-polya-lean/commit/01ba5404c3c774b57f16cdaa35344ea9e63ffd41). This guide describes that Lean source tree. The accompanying editorial corrections and offline checks are subsequent changes. The [concept DOI](https://doi.org/10.5281/zenodo.25677018) identifies the project across versions. The [version DOI ending in 019](https://doi.org/10.5281/zenodo.25677019) identifies the **v3.0.0** deposit.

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

The operation `bandedHamiltonian` defines a partial-map inverse. The assumptions alone admit constant zero stages, giving $R=0$, and constant $I/2$ stages, giving $K=(4/5)I$ on an infinite-dimensional space. They cannot imply injectivity or compactness in general. The witness `failSafeStageSequence` is a constant reference diagonal. Compactness of the tail **difference** assumes the stated approximation to the reference values.

| Paper result | Formal components | Boundary |
| --- | --- | --- |
| Sections 2–3 | [NewtonPeeling](PrimeHamiltonian/NewtonPeeling.lean), [SpectralEquivalences](PrimeHamiltonian/SpectralEquivalences.lean) | Algebraic peeling, translation and Hausdorff differences. Entireness and the analytic positivity argument remain on paper. |
| Section 4 | [RotationStencil](PrimeHamiltonian/RotationStencil.lean), [JacksonSeparation](PrimeHamiltonian/JacksonSeparation.lean), [FiniteProgram](PrimeHamiltonian/FiniteProgram.lean) | Finite rotations, Jackson estimates and witness ingredients. The prime-stage selection algorithm and its feasibility proof remain on paper. |
| Section 5 | [LimitOperator](PrimeHamiltonian/LimitOperator.lean), [SiteConfinement](PrimeHamiltonian/SiteConfinement.lean), [BandedAssembly](PrimeHamiltonian/BandedAssembly.lean), [PowersStormer](PrimeHamiltonian/PowersStormer.lean), [TauberianSmoothing](PrimeHamiltonian/TauberianSmoothing.lean) | Norm estimates, bounded and finite-coordinate results. Trace-norm convergence, the unbounded domain and dynamics of the paper's operator require additional arguments. |
| Sections 6–8 | [WaveTraceBridge](PrimeHamiltonian/WaveTraceBridge.lean), [WaveTraceConverse](PrimeHamiltonian/WaveTraceConverse.lean) | Doubled algebra, finite cosine bound and finite Fejér witnesses. The wave-trace formula, strict Weil positivity and infinite-time converse are paper results. |
| Appendix A | [FiniteGroupReduction](PrimeHamiltonian/FiniteGroupReduction.lean) | Three-twist identity, cancellation and exponent arithmetic, subject to the input estimates. |
| Arithmetic application | [PrimeHamiltonianApplied](Applied/PrimeHamiltonianApplied.lean) | Window estimate, RH and real-part explicit formula with nonnegativity for `IsCc2Test`. The stage statements keep their hypotheses. |

**Two different bounds.** In `primeRampWindow_of_one_sided_bound` and `conditional_chain_from_prime_bound`, `hP` assumes an eventual bound at every sufficiently large real argument. It implies the window. Some comments use the same name (P) for both hypotheses. The applied proof supplies the window directly.

## 3. Modular scattering endpoint

[ZetaScatteringInner](ModularEndpoint/ZetaScatteringInner.lean) defines $\Theta(q)=\xi(q)/\xi(1+q)$, proves boundary norm one and identifies zeros in the open strip. The completed-ratio identity excludes $q=0,1,-1$. The interior contraction, singular-factor argument, Eisenstein unfolding, Uetake identification and concrete Hardy spaces are developed in the paper.

| Paper result | Formal components | Boundary |
| --- | --- | --- |
| Section 5 | [Sylvester](ModularEndpoint/Sylvester.lean), [PolarTransport](ModularEndpoint/PolarTransport.lean) | Sylvester and polar transport estimates under the stated operator or coordinate hypotheses. |
| Sections 6–7 | [PolarInterpolation](ModularEndpoint/PolarInterpolation.lean), [BlockDecoupling](ModularEndpoint/BlockDecoupling.lean), [DuhamelConvergence](ModularEndpoint/DuhamelConvergence.lean), [DyadicPathAssembly](ModularEndpoint/DyadicPathAssembly.lean), [ObliqueProjection](ModularEndpoint/ObliqueProjection.lean) | Selected interpolation, block, convergence, projection and first-split results. |
| Theorem 1.1 and Proposition 1.3 | [SpectralEndpoint](ModularEndpoint/SpectralEndpoint.lean), [EssentialWall](ModularEndpoint/EssentialWall.lean), [ModelSpaceBridge](ModularEndpoint/ModelSpaceBridge.lean) | Abstract diagonal endpoint, obstruction modulo the closure of finite-rank maps and a two-space interface. |
| Corollary 1.2 | [ModularEndpointApplied](Applied/ModularEndpointApplied.lean) | For a supplied model whose labels are open-strip zeros, the defect vanishes, the rescaled endpoint is isometric for nonnegative time and the essential-norm lower bound holds for positive time. |

In the single-space structure `CoupledModularEndpointModel`, `eigUnitary` and `res_limit_diag` are **inputs**. The null-vector condition on `initialOnK` is separate. The structure does not identify that map with the initial dyadic resolvent. Its nonemptiness example uses artificial labels. The applied theorem requires `hΘ` for every label. Establishing the full label set with multiplicities, constructing the concrete wave space and identifying the unbounded generator are separate paper arguments. The time-map comparison concerns damped evolution.

## How to check the archive

Run the following from the export root with Python 3.11 or newer. Both commands work offline.

```bash
python3 -B scripts/verify_export.py
python3 -B scripts/test_verify_export.py
```

The scanner checks names, import structure, configuration and archived hashes. It does not elaborate Lean. The [source build job](https://github.com/minhtuev/hilbert-polya-lean/actions/runs/52212798972/job/161460467165) reports success on the 83 Mathlib-only files. The [comparator job](https://github.com/minhtuev/hilbert-polya-lean/actions/runs/52212798936/job/161460380810) reports success for four configurations, covering 41 named roots with two Lean modes and four other checkers. The configurations pair each module with itself. Their local import union contains 68 files. The proof dependency sets are narrower than the module imports in general.

The [90-module log](verification/v3.1.0/full_90mod_v31.log) records a successful build with warnings. It includes 139 axiom reports for extensions and their two wrappers. The seven applied files trust precompiled upstream imports. **Independent replay of the full applied import closure remains incomplete.** The [verification guide](VERIFICATION.md) gives the counts, the historical omissions and the limits of this evidence. **This repository does not contain an independent proof of RH.**

## Attribution and license

Minh-Tue Vo (`minhtuev@alum.mit.edu`) directed this work with assistance from Claude, Codex and Gemini in Lean proof drafting, review and verification packaging. See [CITATION.cff](CITATION.cff) for citation metadata. The software is licensed under the [Apache License, Version 2.0](LICENSE).
