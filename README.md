# `hilbert-polya-lean`

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25677019.svg)](https://doi.org/10.5281/zenodo.25677019)
[![Verify Lean 4 Export](https://github.com/minhtuev/hilbert-polya-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/minhtuev/hilbert-polya-lean/actions/workflows/ci.yml)
[![Independent Lean Kernel Verification](https://github.com/minhtuev/hilbert-polya-lean/actions/workflows/lean-kernels.yml/badge.svg)](https://github.com/minhtuev/hilbert-polya-lean/actions/workflows/lean-kernels.yml)

Lean `4.36.0` formalization and verification archive accompanying the three intrinsic Hilbert–Pólya constructions by **Minh-Tue Vo** (December 2026):

1. **Construction I — Prime Jacobi Operators (`HilbertPolya/`, `Audit/`, `Applied/`):** Complete direct-coordinate formalization of **`HilbertPolya.PrimeJacobi.primeJacobiCompact`** ($K$) and **`HilbertPolya.PrimeJacobi.primeJacobiHamiltonian`** ($H$), accompanying [*The Prime Jacobi Operator as a Spectral Corollary of the Riemann Hypothesis*](https://hexagonmath.org/2612.07052v1) (Hexagon [`2612.07052v1`](https://hexagonmath.org/2612.07052v1)).
2. **Construction II — Banded Prime-Form Hamiltonian (`PrimeHamiltonian/`, `Applied/PrimeHamiltonianApplied.lean`):** Machine-checked algebraic, operator-theoretic, Tauberian, converse, finite-group, and applied RH building-block/wrapper modules accompanying [*A Banded Prime-Form Hilbert–Pólya Operator as a Spectral Corollary of the Riemann Hypothesis*](https://hexagonmath.org/2612.07477v1) (Hexagon [`2612.07477v1`](https://hexagonmath.org/2612.07477v1)).
3. **Construction III — Modular Scattering Normal Endpoint (`ModularEndpoint/`, `Applied/ModularEndpointApplied.lean`):** Machine-checked Sylvester, polar-transport, log-convexity, Duhamel, oblique-projection, essential-norm wall, dyadic path assembly, and applied RH building-block/wrapper modules accompanying [*An Intrinsic Modular Hilbert–Pólya Operator as a Spectral Corollary of the Riemann Hypothesis*](https://hexagonmath.org/2612.07064v1) (Hexagon [`2612.07064v1`](https://hexagonmath.org/2612.07064v1)).

> **Permanent Zenodo Archive:** `v3.0.0` DOI [`10.5281/zenodo.25677019`](https://doi.org/10.5281/zenodo.25677019) · All-versions Concept DOI [`10.5281/zenodo.25677018`](https://doi.org/10.5281/zenodo.25677018)

---

## Paper-to-Lean Correspondence

### 1. Construction I: [*The Prime Jacobi Operator*](https://hexagonmath.org/2612.07052v1) (Hexagon [`2612.07052v1`](https://hexagonmath.org/2612.07052v1))

| Paper Object / Result | Lean File & Declaration | Notes / Scope |
| --- | --- | --- |
| Prime Dirichlet germ $D(a)$ (§2.1, eq. (2.1)) | `HilbertPolya/PrimeJacobi/CompactOperator.lean`: `primeJacobiG` | Paper writes $D(a)$; Lean writes `primeJacobiG`. |
| Divided differences $F_j(n)$, moments $m_j$ (§2.1) | `CompactOperator.lean`: `primeJacobiF`, `primeJacobiMoment` | 0-indexed (`m 0`, `m 1`, …). |
| Capped S-fraction $u_j, b_j$ & $J = LL^*$ (§2.2) | `CompactOperator.lean`: `cfPivot`, `cappedB`, `primeJacobiL0`, `primeJacobiJ` | 0-indexed; `norm_primeJacobiJ_le_budget`, `primeJacobiJ_isPositive`, `primeJacobiJ_isCompactOperator`, `primeJacobiJ_isSelfAdjoint`. |
| Seed $C = c P_{\mathbb{C}\delta_0}$, pinching $B$, grades $E_j$, $X$, $K_0$, $K$ (§2.3–2.4) | `CompactOperator.lean`: `primeJacobiSeedOp`, `primeJacobiB`, `gradeSpace`, `gradedX`, `gradedK0`, `primeJacobiCompact` | Unconditional `commutatorAvg` uses a classical `else 0` fallback; uniqueness `∃! B` and $J$-reduction of $E_j$ are proved conditionally under `SpectralDiagData` (`GradeUnitary.lean`). |
| Swap inverse $Q = \sqrt{X(I-X)^{-1}}$, $R$, $H = R^{-1}$ (§2.4) | `HilbertPolya/PrimeJacobi/Hamiltonian.lean`: `gradedY`, `primeJacobiBoundedInv`, `primeJacobiHamiltonian` | Paper writes $Q$; Lean writes `gradedY`. |
| Proposition 2.2 (unconditional $K, R, H$, compact shifted resolvents, $K = (H^2+\tfrac14 I)^{-1}$) | `HilbertPolya/DirectSpectrum/{Sign,Graded,Pair,Shifts}.lean`: `compact_properties`, `prime_pair`, `raw_spectrum`; `SignedTheorem.lean`: `resolvent_pair` | Proves `IsCompactOperator`, `IsSelfAdjoint`, `ker = ⊥`, `‖X‖ < 1`, `graded_pos`, self-adjointness of $H$, compact shifted resolvents, and $K = (H^2+\tfrac14 I)^{-1}$ for arbitrary real sequences. **Paper-only:** trace-class bounds ($\mathrm{Tr}\, J \le c$, $\mathrm{Tr}\, X \le 2c$, $\mathrm{Tr}\, K \le 4c/(1-\tfrac34 c)$), `primeJacobiCompact.IsPositive`, and `SeparableSpace`. |
| Centered prime sum $A(x)$ & Assumption `(P)` (§1.3) | `HilbertPolya/PrimeEstimate/PrimeRamp.lean`: `primeRampG`; `Assembly.lean`: `PrimeSumEstimate` | Lean uses the equivalent rescaled exponent $1/2 + 9\varepsilon$ ($\varepsilon \mapsto \varepsilon/9$) and `∀ y : ℝ`. |
| Proposition 3.3 (`(P) ⇒ RH`) | `HilbertPolya/DirectSpectrum/Levels.lean`: `rh_of_estimate` (via `PrimeEstimate/{ThetaODE,ThetaTransform,Commutator,Assembly}.lean`) | Lean formalizes **necessity** `(P) ⇒ RH` via locally uniform holomorphic approximants and Cauchy's argument principle. Sufficiency `RH ⇒ (P)` is proved in the paper only; `Applied/RHBridge.lean` extracts `(P)` directly from an intermediate theorem in `riemann-hypothesis`. |
| Lemma 4.1–4.2 & Proposition 4.3 (moments, bidiagonalization, cap inactivity, $V_e J V_e^* = T^2$) | `HilbertPolya/DirectSpectrum/{Samples,Walks,Chain,Cyclic,Basis,Data}.lean`: `raw_moment`, `actual_cap`, `intertwines`, `dataOfEstimate` | Full conditional identification of moments, walks, Bessel bound, and unitary equivalence. |
| Proposition 5.1 & Theorem 1.1 (compact & signed spectrum, multiplicities, resolvent pair) | `HilbertPolya/DirectSpectrum/{CompactTheorem,SignedTheorem}.lean`: `compact_statement`, `witnessed`, `both_forms` | Direct coordinate proofs (`CD = 0`) matching `IsHilbertPolyaCompact` and `IsHilbertPolyaUnboundedStrip`. |
| Corollary 1.2 (unconditional spectral realization via cited RH theorem) | `Applied/{CompactApplied,SignedApplied,Solution}.lean` | Proves `Solution.exists_hilbertPolyaCompact` (exact `Challenge.lean:77` type) and `Direct.both_from_projected` against precompiled `.olean` archives of `riemann-hypothesis @ c592e91e`. |
| Section 6 converses (Propositions 6.1–6.2: scalar resolvent, Fredholm determinant, $e_r$) | *Paper-only* | Established by conventional proof in `PrimeJacobi.pdf`. |

---

### 2. Construction II: [*A Banded Prime-Form Hilbert–Pólya Operator*](https://hexagonmath.org/2612.07477v1) (Hexagon [`2612.07477v1`](https://hexagonmath.org/2612.07477v1), `PrimeHamiltonian/`, 14 modules + `Applied/PrimeHamiltonianApplied.lean`)

| Paper Result | Lean File & Key Declarations | Scope / Boundaries |
| --- | --- | --- |
| Lemma 3.1 & §3 (Newton determinant peeling & binomial translation) | `PrimeHamiltonian/NewtonPeeling.lean`: `peelCoeff_newton_shift`, `translateCoeff_comp`, `translateCoeff_neg_comp` | Exact algebraic peeling shift and translation inversion; analytic entireness / zero residual mass (Prop. 3.3) are paper-only. |
| Cor. 3.2, Prop. 5.1 (eq. 5.1), Prop. 8.5, Thm. 8.4 (budget, Hausdorff–Bernstein, quartet obstruction, conditional chain) | `PrimeHamiltonian/SpectralEquivalences.lean`: `stageV_hasSum_stageTau`, `evalMom_hausdorff_poly`, `evalMom_bernsteinPoly_nonneg`, `finite_trace_quartet_obstruction`, `conditional_chain_from_prime_bound` | Exact stagewise budget $\sum v_{n+k} = \tau_n$; Hausdorff $\Rightarrow$ Bernstein positivity; weighted power-moment quartet obstruction via Vandermonde invertibility (unweighted rational-function IFT version of Prop. 8.5 is paper-only). |
| §4.2 & Fig. 3 (two-layer $\pi/4$-rotation stencil) | `PrimeHamiltonian/RotationStencil.lean`: `U_transpose_mul`, `U_mul_transpose`, `U_support_radius_le_two`, `conj_diag_bandwidth_le_four`, `cutLeakageSq_eq_quarter`, `cutLeakageSq_ge_one_eighth` | Exact orthogonality, bandwidth $\le 4$, and interior squared HS cut leakage $1/4 \ge 1/8$ on `Fin (2m)`. |
| Lemma 4.3 (Jackson moments, dyadic cuts & dual $\ell^1$ separation) | `PrimeHamiltonian/JacksonSeparation.lean`: `jackson_moment_bound`, `dyadicY_step_identity`, `dyadicY_tail_bound`, `dual_l1_eigenvalue_separation` | Exact Jackson moment bound, dyadic cut identities, and dual $\ell^1$ eigenvalue separation; trigonometric approximation error $|p_b - \vartheta_b| \le 9\pi\sqrt{3}/(4J)$ is paper-only. |
| Prop. 4.4 (tail control, tie-breaking & rotated block extension) | `PrimeHamiltonian/FiniteProgram.lean`: `tail_sum_le_of_dyadic_moment`, `tieBreak_strict_anti_and_cost`, `rotatedBlockWitness_symm_and_band4` | Constructive witness ingredients; Tarski quantifier elimination (Lemma 4.2) and full inductive feasibility assembly are paper-only. |
| Props. 5.1 & 5.4 (banded Cauchy limit & finite-section rule) | `PrimeHamiltonian/LimitOperator.lean`: `limit_operator_of_banded_cauchy`, `finite_section_preserves_reducing_eigenvector`, `finite_section_eigenvector_below_gap` | Operator-norm Cauchy limit on `ℓ²(ℕ, ℂ)` preserving self-adjointness, positivity, contraction, and bandwidth $\le 4$; finite-section rule proved for bounded `A : H →L[ℂ] H` (unbounded domain version is paper-only). |
| Props. 5.2(1), 5.3(2) (eq. 5.5), 5.6 (site confinement, column Sylvester, finite Schur bound) | `PrimeHamiltonian/SiteConfinement.lean`: `functional_calculus_vanishes_of_ordered_supports`, `gapped_sylvester_hs_bound`, `column_sylvester_enclosure`, `bandwidth_four_opNorm_sq_le` | Finite spectral-coordinate proofs of functional-calculus bandwidth $\le r$, column Sylvester HS enclosure, and $3\varepsilon$ Schur bound. |
| Prop. 5.3(1) (Schatten resolvent Lipschitz & Powers–Størmer) | `PrimeHamiltonian/PowersStormer.lean`: `norm_cayleyK_sub_le`, `norm_two_cayleyK_sub_le`, `powers_stormer_eigenbasis` | Operator-norm Lipschitz constants $16, 32$ and finite-eigenbasis Powers–Størmer inequality; Schatten-1 norm convergence is paper-only. |
| Prop. 5.6 (second-order Poisson kernel & Tauberian error) | `PrimeHamiltonian/TauberianSmoothing.lean`: `secondOrderKernel_eq`, `tauberianErrorL_neg`, `tauberianErrorL_cubic_tail`, `hasDerivAt_rvmMainTerm` | Exact $2P_1 - P_2$ identity, oddness, $O(u^{-3})$ tail, and $\Psi_0'$ derivative; translated vague limit (Lemma 5.5) is paper-only. |
| Thm. 1.1, Props. 5.1 & 5.6, §8.1 (RvM diagonal, infinite-dim bandwidth-4 compactness, mixing persistence) | `PrimeHamiltonian/BandedAssembly.lean`: `existsUnique_rvmDiag`, `rvmDiag_ge_two_pi_div_log`, `bandwidth_four_tail_opNorm_le`, `bandwidth_four_compact_of_column_decay`, `mixing_leakage_persists_in_limit` | Unique RvM diagonal $d_j > 2\pi e$ with $2\pi j/\log j \le d_j$; infinite-dimensional `ℓ²(ℕ, ℂ)` compactness `C ∈ closure(FiniteRank)` with `‖C - C P_m‖ ≤ 3ε`; finite-matrix mixing persistence. |
| §§2, 5.2, 6.1, 7.1 (doubled diagonalization, paired resolvent, Bohr mean, bridge to `(P)`) | `PrimeHamiltonian/WaveTraceBridge.lean`: `hadamardW_conj_doubledH`, `paired_resolvent_imag_axis`, `bohr_oscillating_mean_bound`, `primeRampWindow_of_one_sided_bound` | Links `PrimeHamiltonian`'s one-sided prime bound `(P)` directly into `HilbertPolya.PrimeRampWindow`. |
| Thm. 7.1(2), Lemma 7.3, Prop. 7.4, Thm. 8.4 (one-sided constant `2`, Fejér sharpness, 7-way cycle) | `PrimeHamiltonian/WaveTraceConverse.lean`: `cosine_mean_bound`, `one_sided_multiplicity_bound`, `fejer_constant_two_sharp`, `seven_way_equivalence_cycle` | Proves `|Δ_{k₀}| ≤ 2M` for finite cosine polynomials and exact Fejér sharpness `D_N(u) ≤ 1`; full infinite Bohr/Laplace converse and analytic 7-way equivalences are paper-only. |
| Appendix A (Lemma A.1, Cor. A.3: three-twist indicator & `61/8 < 8` saving) | `PrimeHamiltonian/FiniteGroupReduction.lean`: `three_twist_indicator`, `linear_constant_cancellation`, `two_point_remainder_bound`, `corollary_A3_exponent_gap` | Algebraic three-twist indicator, drift cancellation, abstract power-law remainder, and exact $5 + 21/8 = 61/8 < 8$ accounting. |
| Thm. 1.1 & §§4–5 (concrete RvM diagonal, fail-safe seed & compact tail difference, assembled stage limit, chiral operators $K, R = H^{-1}, H, \Gamma$) | `PrimeHamiltonian/ConcreteBandedOperator.lean`: `rvmDiagSeq`, `failSafeSeed`, `failSafeDiffOp_compact`, `BandedStageSequence`, `failSafeStageSequence`, `assembledSeed_properties`, `chiralGamma_anticomm_bandedBoundedInv`, `bandedK_mul_one_add_quarter_R_sq`, `assembledSeed_resolvent_factorization` | Constructs concrete RvM diagonal & fail-safe seed/compact tail on $\ell^2(\mathbb{N},\mathbb{C})$, norm-limit all-power polynomial four-site confinement (Prop. 5.1), explicit non-vacuity witness, and doubled chiral operators $(K, R = H^{-1}, H = R^{-1}, \Gamma)$ with $\Gamma R + R\Gamma = 0$ and $K(I + \frac14 R^2) = R^2$ specialized to `assembledSeed S`. **Paper-only:** Borel/time-evolution confinement $e^{-itH}$ (Prop. 5.2), unbounded domain/self-adjointness of `bandedHamiltonian`, and $\ker(\text{assembledSeed } S) = \{0\}$. |
| Applied RH closure | `Applied/PrimeHamiltonianApplied.lean`: `primeRampWindow_unconditional`, `riemannHypothesis_unconditional`, `weilExplicitFormula_unconditional`, `weilPositivity_unconditional`, `primeHamiltonian_applied_bundle`, `primeHamiltonian_concrete_stage_applied` | Unconditional `(P)`, RH, zeta-zero $C_c^2(\mathbb{R})$ Weil explicit formula & nonnegativity (via `c592e91e`), bundled with RvM diagonal existence, stagewise budget, concrete assembled-stage confinement, chiral anticommutation, resolvent factorization, and fail-safe tail compactness. **Paper-only:** operator wave-trace contour Thm. 6.3, strict logarithmic-domain positivity Prop. 6.4, Fredholm determinant Thm. 8.3. |

---

### 3. Construction III: [*An Intrinsic Modular Hilbert–Pólya Operator*](https://hexagonmath.org/2612.07064v1) (Hexagon [`2612.07064v1`](https://hexagonmath.org/2612.07064v1), `ModularEndpoint/`, 11 modules + `Applied/ModularEndpointApplied.lean`)

| Paper Result | Lean File & Key Declarations | Scope / Boundaries |
| --- | --- | --- |
| Lemmas 5.2–5.3 (eqs. 5.3–5.4: positive HS Sylvester bound) | `ModularEndpoint/Sylvester.lean`: `sylvester_hs_bound`, `direct_sum_sylvester_hs_bound` | Finite spectral-coordinate HS bound `‖X‖₂ ≤ ‖E‖₂ + ‖F‖₂` with zero positive lower bound on `v, w > 0`. |
| Lemma 5.3 & Prop. 6.2 Steps 2–3 (eqs. 5.5–5.6, 6.5–6.6: polar step & dyadic Cauchy) | `ModularEndpoint/PolarTransport.lean`: `resolvent_sylvester_identity`, `reflected_parameter_margin`, `polar_step_direct_sum_bound`, `polar_step_asymptotic_rate`, `dyadic_cauchy_limit` | Exact operator resolvent-Sylvester identity, `(32/7) √K₂ h t^{-3/2} √(log(2+t))` rate, and Banach-space `2^{-n}` Cauchy limit. |
| Lemma 6.1(2)–(3) (eq. 6.2: HS log-convexity & Jordan squeezing) | `ModularEndpoint/PolarInterpolation.lean`: `interpOp_intertwine`, `polar_interp_hs_log_convex`, `jordan_kernel_finrank_eq_of_injective_intertwine` | Finite spectral-coordinate HS log-convexity and generalized-eigenspace `finrank` squeezing; three-lines semigroup interpolation Lemma 6.1(1) is paper-only. |
| §6.2, Prop. 6.2 Step 1, Prop. 7.1 (block decoupling & first-split `C = 0` detection) | `ModularEndpoint/BlockDecoupling.lean`: `blockLower_norm_le_of_mem_unit_interval`, `lowerLeft_norm_le_sub_upper`, `first_split_detects_defect_zero` | Formalized on `E₁ × E₂` (same convex-combination identity holds on Hilbert direct sum); exact Schwarz-reflection first-split equivalence. |
| Prop. 6.2 Steps 3–5 (common-center shift, kernel exclusion, Duhamel bound) | `ModularEndpoint/DuhamelConvergence.lean`: `common_center_resolvent_shift`, `common_center_outer_norm_le`, `limiting_resolvent_injective`, `duhamel_identity`, `duhamel_perturbation_bound` | Complete Banach-space common-center `9/8` bound, kernel exclusion, and `h |u| e^{|u|/2} ‖v‖` Duhamel estimate. |
| Thm. 1.1(1)–(2) & Prop. 6.2 (dyadic path gluing, limiting resolvent identity & normality) | `ModularEndpoint/DyadicPathAssembly.lean`: `dyadic_resolvent_limit_and_identity`, `norm_limit_isNormal_of_dyadic_commutator`, `dyadicGlue_tail_bound`, `dyadicGlue_continuousWithinAt_one` | Operator-norm resolvent limit preserving first resolvent identity and normality (`star R * R = R * star R`), plus glued path tail bound and endpoint continuity at `θ = 1`. |
| Prop. 6.3 (Kato oblique projection intertwiner) | `ModularEndpoint/ObliqueProjection.lean`: `finrank_range_eq_of_norm_sub_lt_one` | Explicit invertibility of `W = P Q + (1-P)(1-Q)` for `‖P - Q‖ < 1` and `finrank` invariance of ranges. |
| Prop. 1.3 (essential-norm wall & non-similarity) | `ModularEndpoint/EssentialWall.lean`: `modular_endpoint_wall_at_u` | Abstract Banach-space wall `c ≤ ‖S - (T + K)‖` for `K ∈ closure(FiniteRank)` and non-similarity. |
| Thm. 1.1(3), Cor. 1.2, Prop. 1.3 (normal endpoint `defectOp` & `endpointSemigroup`) | `ModularEndpoint/SpectralEndpoint.lean`: `defectOp_isSelfAdjoint`, `defectOp_eq_zero_iff_critical_line`, `endpointSemigroup_essential_wall`, `rescaled_endpointSemigroup_isometry_of_critical_line` | Explicit diagonal `defectOp` (`‖C‖ ≤ 1/2`, `C = 0 ↔ ∀ k, Re(ρ_k) = 1/2`), damped contraction `T_u`, `e^{-u}` wall, and critical-line isometry on `ℓ²(ι, ℂ)`. |
| §§2–3, Thm. 1.1, Cor. 1.2, Prop. 1.3 (scattering symmetries & abstract interface) | `ModularEndpoint/ModelSpaceBridge.lean`: `scatteringEig_conj`, `scatteringEig_schwarz`, `damped_semigroup_eig_eq`, `abstract_modular_endpoint_theorem` | Exact `λ(ρ) = i(ρ - 1/2)` symmetries and damped eigenvalue identity `e^{-u/2} e^{i u λ(ρ)} = e^{-u ρ}`. `AbstractModularModel` bundles the dyadic resolvent half on `K` alongside the diagonal endpoint wall half on `ZeroSpace ι` for `u > 0` (matching the adjoint compression $Z_{\mathbb{K}}(u)^*$). |
| §§2–3, Thm. 1.1, Cor. 1.2, Prop. 1.3 (concrete $\Theta(q) = \xi(q)/\xi(1+q)$ & coupled single-space model on $K$) | `ModularEndpoint/ZetaScatteringInner.lean`: `modularXi`, `modularTheta`, `modularTheta_eq_blaschke_mul_completedRatio`, `differentiableAt_modularTheta_of_re_nonneg`, `norm_modularTheta_on_imag_axis`, `modularTheta_eq_zero_iff_riemannZeta_eq_zero`, `CoupledModularEndpointModel`, `coupled_modular_endpoint_theorem`, `nonempty_coupledModularEndpointModel` | Builds $\Theta(q) = \xi(q)/\xi(1+q)$ (eq. (2.4)) directly from Mathlib's `completedRiemannZeta₀`, proving eq. (2.1) pole cancellation, holomorphy on $\operatorname{Re} q \ge 0$, exact unimodularity $|\Theta(iy)| = 1$ (Lemma 2.1), and critical-strip zero equivalence $\Theta(q) = 0 \iff \zeta(q) = 0$; couples the dyadic resolvent and normal endpoint $(C_K, T_K(u), e^{-u}\text{ wall})$ on a single Hilbert space $K$ via postulated limiting diagonalization `eigUnitary` (with non-vacuity witness and proved $C_K R_\infty(z) = R_\infty(z) C_K$). |
| Applied Cor. 1.2 & Prop. 7.1 | `Applied/ModularEndpointApplied.lean`: `modular_endpoint_selfAdjoint_unconditional`, `abstract_modular_model_unconditional`, `modularTheta_zeros_on_critical_line_unconditional`, `coupled_modular_endpoint_unconditional` | Unconditional critical-line location of `modularTheta` zeros, `defectOp`/`defectOpOnK = 0`, real scattering eigenvalues, critical-line isometry, essential-norm wall on $K$, and empty upper half-strip (via `c592e91e`). |

**Paper-Only / Not Formalized in Lean for Construction III:** Interior contraction $|\Theta(q)| \le 1$ on $\operatorname{Re} q > 0$, real-ray decay $\Theta(R) \sim \sqrt{2\pi/R}$, absence of a singular inner factor (Prop. 2.2), concrete modular surface $\mathrm{PSL}_2(\mathbb{Z})\backslash\mathbb{H}$ realization (Eisenstein series $E(\tau,s)$, unfolding isometry, equivalence with Uetake's generator $-2A_c$), Hardy space $H^2$ and strip-quotient model spaces $K_\Theta(I)$, uniform HS resolvent estimates on strips, infinite-dimensional $\mathfrak{S}_2$ spectral calculus, derivation of `eigUnitary` from polar transport, and the reproducing-kernel sequence proving `HasNullVectorsOnFiniteCodim` for $Z_{\mathbb{K}}(u)^*$ ($u > 0$).

---

## Scope & Trust Boundaries

1. **Intrinsic operator definitions vs. RH-strength arithmetic input:**
   Both `primeJacobiCompact` and `primeJacobiHamiltonian` pass the transitive dependency linter `#hp_natural` (`HilbertPolya/PrimeJacobi/Naturality.lean`), confirming zero dependence on `riemannZeta`, `completedRiemannZeta`, zero sets, or nonstandard axioms. Identifying the spectrum with the nontrivial zeta zeros requires `PrimeSumEstimate` (equivalent to RH). **This repository does not contain an independent proof of RH.**
2. **Untouched `Challenge.lean` and the unbounded strip specification:**
   [`Challenge.lean`](Challenge.lean) is frozen byte-for-byte identical to `v1.0.0` (SHA-256 `17bf2293…`) and intentionally retains its single documented open `sorry` at line 77 (`HilbertPolya.exists_hilbertPolyaCompact`). `Applied/Solution.lean` proves `type_of% @HilbertPolya.exists_hilbertPolyaCompact` with `0` `sorry` and standard axioms only. Because `IsHilbertPolyaUnbounded` (`Challenge.lean:58–68`) omits an `IsNontrivialZero` guard at trivial zeros, the signed Hamiltonian theorems prove the corrected predicate `IsHilbertPolyaUnboundedStrip` (`HilbertPolya/Analytic/WeilExplicitFormula.lean:752`).
3. **Direct coordinate proof (`CD = 0`) vs. legacy transfer controls:**
   All main proofs in `HilbertPolya/DirectSpectrum/` avoid the legacy Weil–Christoffel–Darboux diagonal-witness transfer (`CD = 0`), verified by `Audit/CompactAudit.lean` and `Audit/SignedAudit.lean` alongside active positive detection controls (`CD > 0`).
4. **Compiled imports vs. from-scratch kernel replay:**
   Tier 2 applied builds (`Applied/`) type-check in Lean `4.36.0` against SHA-256-pinned precompiled `.olean` archives of `mathlib4` (`fc4f59e5`) and `leanprover-community/riemann-hypothesis` (`c592e91e`, 149,237 modules; built by upstream with `maxHeartbeats = 4000000`). Independent from-scratch empty-kernel replay of the 1.49M-declaration upstream archive remains **incomplete** (stalling at resource limits on upstream declarations `#66 GlobalTheory.segment_nu_nu` and `#71 GlobalTheory.speh_quotient_isL`); see [`VERIFICATION.md`](VERIFICATION.md) §5 and [`verification/README.md`](verification/README.md).

---

## Repository Layout (90 Modules across 6 Libraries)

```text
├── lean-toolchain                  # leanprover/lean4:v4.36.0
├── lakefile.toml                   # 6 libraries: Challenge, HilbertPolya, Audit, Applied, ModularEndpoint, PrimeHamiltonian
├── lake-manifest.json              # Pinned mathlib4 @ fc4f59e577feb1a4956671bc04ac18aaaf8cd842
├── Challenge.lean                  # Frozen specification file (sole documented sorry at L77)
├── HilbertPolya/                   # Tier 1 core (52 modules, Mathlib only — zero Audit/Applied imports)
│   ├── PrimeJacobi/                #   4 modules: Naturality, CompactOperator, Hamiltonian, GradeUnitary
│   ├── PrimeEstimate/              #  12 modules: PrimeRamp, ThetaKernel, ..., Assembly
│   ├── Analytic/                   #  16 modules: ZeroSummability, ..., WeilUnboundedOperator
│   └── DirectSpectrum/             #  20 modules: Levels, ..., CompactTheorem, Sign..SignedTheorem
├── Audit/                          # Tier 1b route-separation audits & legacy controls (5 modules)
├── ModularEndpoint/                # Construction III formalization (11 modules, Mathlib only)
├── PrimeHamiltonian/               # Construction II formalization (14 modules, Mathlib + HilbertPolya bridge)
├── Applied/                        # Tier 2 applied RH closure (7 modules; requires upstream RH @ c592e91e)
│   ├── RHBridge.lean
│   ├── PrimeEstimateFromRH.lean
│   ├── CompactApplied.lean
│   ├── SignedApplied.lean
│   ├── Solution.lean
│   ├── ModularEndpointApplied.lean
│   └── PrimeHamiltonianApplied.lean
├── scripts/
│   └── verify_export.py            # Zero-dependency offline layout, closure, hygiene & receipt auditor
├── paper_lean_map.json             # Machine-readable paper-to-Lean coverage map for all 3 papers
├── verification/                   # Full 90-module v3.1.0 + v3.0.0 + v2.0.0 + historical v1.0.0 receipts & kernel configs
├── VERIFICATION.md                 # Exact build options, Tier 2 reproduction, and replay diagnostics
├── CITATION.cff
└── LICENSE                         # Apache-2.0
```

---

## Reproducing & Auditing

### Mode A — Conditional & Extension Build (Mathlib Only, Standard Machine / CI)

Compiles all **83** Tier 1 Mathlib-only modules (`Challenge` + `HilbertPolya` + `Audit` + `ModularEndpoint` + `PrimeHamiltonian`), running `#hp_check_compact_routes`, `#hp_check_signed_routes`, `#hp_natural`, and `#print axioms`:

```bash
lake exe cache get
lake build
```

### Mode B — Offline Structure, Closure & Receipt Audit (Zero Lean Required)

```bash
python3 -B scripts/verify_export.py
```

Also validates [`paper_lean_map.json`](paper_lean_map.json) against the live `.lean` sources.

### Mode B2 — Independent Six-Kernel Paranoid Replay (CI Workflow)

[`.github/workflows/lean-kernels.yml`](.github/workflows/lean-kernels.yml) runs Lean `4.36.0`'s built-in `lake comparator --paranoid --json` across all six independent kernels (`lean paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`, `lean default`) on the Tier 1 proof closures of `ModularEndpoint`, `PrimeHamiltonian`, and `PrimeJacobi` (`verification/kernels/comparator_*.json`), publishing JSON receipts as workflow artifacts.

### Mode C — Applied RH Closure (`Applied/`, 7 Modules)

The seven modules under `Applied/` import 26 upstream modules from `leanprover-community/riemann-hypothesis` at `c592e91eb8f41bfd149227c09460fae0c17bf3c5` (peak type-checking RAM ~84–88 GiB) and are excluded from `defaultTargets` and standard GitHub Actions runners. See [`VERIFICATION.md`](VERIFICATION.md) §4 for exact reproduction steps.

---

## Attribution & AI-Assisted Development Disclosure

Authored and directed by **Minh-Tue Vo** (`minhtuev@alum.mit.edu`), developed with assistance from large language model coding and theorem-proving agents (Claude, Codex, and Gemini) used for Lean proof drafting, static auditing, and verification packaging under human review. All 89 proof and audit modules (outside the untouched open specification statement at `Challenge.lean:77`) compile cleanly under Lean `4.36.0` with zero `sorry`s and standard axioms `[propext, Classical.choice, Quot.sound]` only, within the explicit trust boundaries documented above and in [`VERIFICATION.md`](VERIFICATION.md).

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
