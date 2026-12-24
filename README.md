# `hilbert-polya-lean`

Lean `4.36.0` formalization and verification archive for the prime-built Jacobi Hilbert–Pólya operators **`HilbertPolya.PrimeJacobi.primeJacobiCompact`** (compact self-adjoint resolvent $K$) and **`HilbertPolya.PrimeJacobi.primeJacobiHamiltonian`** (signed self-adjoint Hamiltonian $H$), accompanying *The Prime Jacobi Operator as a Spectral Corollary of the Riemann Hypothesis* (Minh-Tue Vo, December 2026).

---

## Paper-to-Lean Correspondence

The table below maps the mathematical objects and results of *The Prime Jacobi Operator as a Spectral Corollary of the Riemann Hypothesis* (`PrimeJacobi.pdf`) to their exact Lean definitions and theorems (noting notation differences and exact formalization boundaries):

| Paper Object / Result | Lean File & Declaration | Notes / Scope |
| --- | --- | --- |
| Prime Dirichlet germ $D(a)$ (§2.1, eq. (2.1)) | `HilbertPolya/PrimeJacobi/CompactOperator.lean`: `primeJacobiG` | Paper writes $D(a)$; Lean writes `primeJacobiG`. |
| Divided differences $F_j(n)$, moments $m_j$ (§2.1) | `CompactOperator.lean`: `primeJacobiF`, `primeJacobiMoment` | 0-indexed (`m 0`, `m 1`, …). |
| Capped S-fraction $u_j, b_j$ & $J = LL^*$ (§2.2) | `CompactOperator.lean`: `cfPivot`, `cappedB`, `primeJacobiL0`, `primeJacobiJ` | 0-indexed; `norm_primeJacobiJ_le_budget`, `primeJacobiJ_isPositive`, `primeJacobiJ_isCompactOperator`, `primeJacobiJ_isSelfAdjoint`. |
| Seed $C = c P_{\mathbb{C}\delta_0}$, pinching $B$, grades $E_j$, $X$, $K_0$, $K$ (§2.3–2.4) | `CompactOperator.lean`: `primeJacobiSeedOp`, `primeJacobiB`, `gradeSpace`, `gradedX`, `gradedK0`, `primeJacobiCompact` | Unconditional `commutatorAvg` uses a classical `else 0` fallback; uniqueness `∃! B` and $J$-reduction of $E_j$ are proved conditionally under `SpectralDiagData` (`GradeUnitary.lean`). |
| Swap inverse $Q = \sqrt{X(I-X)^{-1}}$, $R$, $H = R^{-1}$ (§2.4) | `HilbertPolya/PrimeJacobi/Hamiltonian.lean`: `gradedY`, `primeJacobiBoundedInv`, `primeJacobiHamiltonian` | Paper writes $Q$; Lean writes `gradedY`. |
| Proposition 2.2 (unconditional $K, R, H$, compact shifted resolvents, $K = (H^2+\tfrac14 I)^{-1}$) | `HilbertPolya/DirectSpectrum/{Sign,Graded,Pair,Shifts}.lean`: `compact_properties`, `prime_pair`, `raw_spectrum`; `SignedTheorem.lean`: `resolvent_pair` | Proves `IsCompactOperator`, `IsSelfAdjoint`, `ker = ⊥`, `‖X‖ < 1`, `graded_pos`, self-adjointness of $H$, compact shifted resolvents, and $K = (H^2+\tfrac14 I)^{-1}$ for arbitrary real sequences. **Not formalized in Lean:** operator trace-class bounds ($\mathrm{Tr}\, J \le c$, $\mathrm{Tr}\, X \le 2c$, $\mathrm{Tr}\, K \le 4c/(1-\tfrac34 c)$), `primeJacobiCompact.IsPositive`, and `SeparableSpace`. |
| Centered prime sum $A(x)$ & Assumption `(P)` (§1.3) | `HilbertPolya/PrimeEstimate/PrimeRamp.lean`: `primeRampG`; `Assembly.lean`: `PrimeSumEstimate` | Lean uses the equivalent rescaled exponent $1/2 + 9\varepsilon$ ($\varepsilon \mapsto \varepsilon/9$) and `∀ y : ℝ`. |
| Proposition 3.3 (`(P) ⇒ RH`) | `HilbertPolya/DirectSpectrum/Levels.lean`: `rh_of_estimate` (via `PrimeEstimate/{ThetaODE,ThetaTransform,Commutator,Assembly}.lean`) | Lean formalizes **necessity** `(P) ⇒ RH` via locally uniform holomorphic approximants and Cauchy's argument principle (not the paper's zero-dividing filters). Sufficiency `RH ⇒ (P)` is proved in the paper only; `Applied/RHBridge.lean` extracts `(P)` directly from an intermediate theorem in `riemann-hypothesis`. |
| Lemma 4.1–4.2 & Proposition 4.3 (moments, bidiagonalization, cap inactivity, $V_e J V_e^* = T^2$) | `HilbertPolya/DirectSpectrum/{Samples,Walks,Chain,Cyclic,Basis,Data}.lean`: `raw_moment`, `actual_cap`, `intertwines`, `dataOfEstimate` | Full conditional identification of moments, walks, Bessel bound, and unitary equivalence. |
| Proposition 5.1 & Theorem 1.1 (compact spectrum & multiplicities) | `HilbertPolya/DirectSpectrum/CompactTheorem.lean`: `chart`, `action`, `orders`, `compact_statement`, `witnessed` | Direct coordinate proof matching `Challenge.lean`'s `IsHilbertPolyaCompact`. |
| Theorem 1.1 (signed Hamiltonian spectrum, multiplicities & resolvent pair) | `HilbertPolya/DirectSpectrum/SignedTheorem.lean`: `both_forms` | Direct coordinate proof matching `IsHilbertPolyaUnboundedStrip` (defined in `HilbertPolya/Analytic/WeilExplicitFormula.lean:752`) and `Paired` (definitionally equal to `ResolventPair` in `Audit/LegacySignedControl.lean`). |
| Corollary 1.2 (unconditional spectral realization via cited RH theorem) | `Applied/CompactApplied.lean`, `Applied/SignedApplied.lean`, `Applied/Solution.lean` | Proves `Solution.exists_hilbertPolyaCompact` (exact `Challenge.lean:77` type) and `Direct.both_from_projected` against precompiled `.olean` archives of `riemann-hypothesis @ c592e91e`. |
| Section 6 converses (Propositions 6.1–6.2: scalar resolvent, Fredholm determinant, $e_r$) | *Not formalized in Lean* | Established by conventional proof in `PrimeJacobi.pdf`. |

---

## Scope & Trust Boundaries

1. **Intrinsic operator definitions vs. RH-strength arithmetic input:**
   Both `primeJacobiCompact` and `primeJacobiHamiltonian` pass the transitive dependency linter `#hp_natural` (`HilbertPolya/PrimeJacobi/Naturality.lean`), confirming zero dependence on `riemannZeta`, `completedRiemannZeta`, zero sets, or nonstandard axioms. Identifying the spectrum with the nontrivial zeta zeros requires `PrimeSumEstimate` (equivalent to RH). **This repository does not contain an independent proof of RH.**
2. **Untouched `Challenge.lean` and the unbounded strip specification:**
   [`Challenge.lean`](Challenge.lean) is frozen byte-for-byte identical to `v1.0.0` (SHA-256 `17bf2293…`) and intentionally retains its single documented open `sorry` at line 77 (`HilbertPolya.exists_hilbertPolyaCompact`), along with its original historical header comments. Note two important facts about `Challenge.lean`:
   - `IsHilbertPolyaCompact` (`Challenge.lean:32–38`) is mathematically sound; [`Applied/Solution.lean`](Applied/Solution.lean) proves `type_of% @HilbertPolya.exists_hilbertPolyaCompact` with `0` `sorry` and standard axioms `[propext, Classical.choice, Quot.sound]` only, rejecting any dependence on the open declaration.
   - `IsHilbertPolyaUnbounded` (`Challenge.lean:58–68`) omits an `IsNontrivialZero` guard in its multiplicity clause and is therefore vacuously unsatisfiable at trivial zeta zeros $\rho = -2, -4, \dots$ ($\gamma = \tfrac{5}{2}i, \dots$). Because `Challenge.lean` is frozen verbatim, the signed Hamiltonian theorems prove the corrected, mathematically sound predicate `IsHilbertPolyaUnboundedStrip` (`HilbertPolya/Analytic/WeilExplicitFormula.lean:752`), which guards multiplicities by `IsNontrivialZero`.
3. **Direct coordinate proof (`CD = 0`) vs. legacy transfer controls:**
   Here **`CD`** refers to the legacy Weil-form / Christoffel–Darboux diagonal-witness transfer route (`weilCDResolvent`, `weilCDHamiltonian`, `CDIndex`, `CDHilbert`, `primeJacobiToCDUnitary`, `cdMass`, `cdResolvent`, `cdHamiltonian`). All main proofs in `HilbertPolya/DirectSpectrum/` avoid that transfer completely (`CD = 0`), verified by route-separation audits in `Audit/CompactAudit.lean` and `Audit/SignedAudit.lean` alongside active positive detection controls in `Audit/LegacyCompactControl.lean` and `Audit/LegacySignedControl.lean` (`CD > 0`).
4. **Compiled imports vs. from-scratch kernel replay:**
   Tier 2 applied builds (`Applied/`) type-check in Lean `4.36.0` against SHA-256-pinned precompiled `.olean` archives of `mathlib4` (`fc4f59e5`) and `leanprover-community/riemann-hypothesis` (`c592e91e`, 149,237 modules; built by upstream with `maxHeartbeats = 4000000`). Independent from-scratch empty-kernel replay of the 1.49M-declaration upstream archive remains **incomplete**: an earlier full replay verified 40.1% (`597,981 / 1,491,852` declarations) before terminating with exit `137`, and targeted follow-up replays encountered resource stalls on upstream declarations `#66` (`GlobalTheory.segment_nu_nu`) and `#71` (`GlobalTheory.speh_quotient_isL`); see [`VERIFICATION.md`](VERIFICATION.md) §5 and [`verification/README.md`](verification/README.md) for the complete diagnostic record.

---

## Repository Layout (63 Modules across 4 Libraries)

```text
├── lean-toolchain                  # leanprover/lean4:v4.36.0
├── lakefile.toml                   # 4 libraries: Challenge, HilbertPolya, Audit, Applied
├── lake-manifest.json              # Pinned mathlib4 @ fc4f59e577feb1a4956671bc04ac18aaaf8cd842
├── Challenge.lean                  # Frozen specification file (sole documented sorry at L77)
├── HilbertPolya/                   # Tier 1 core (52 modules, Mathlib only — zero Audit/Applied imports)
│   ├── PrimeJacobi/                #   4 modules: Naturality, CompactOperator, Hamiltonian, GradeUnitary
│   ├── PrimeEstimate/              #  12 modules: PrimeRamp, ThetaKernel, ..., Assembly
│   ├── Analytic/                   #  16 modules: ZeroSummability, ..., WeilUnboundedOperator
│   └── DirectSpectrum/             #  20 modules: Levels, ..., CompactTheorem, Sign..SignedTheorem
├── Audit/                          # Tier 1b route-separation audits & legacy controls (5 modules)
│   ├── LegacyBridge.lean
│   ├── LegacyCompactControl.lean
│   ├── LegacySignedControl.lean
│   ├── CompactAudit.lean
│   └── SignedAudit.lean
├── Applied/                        # Tier 2 applied RH closure (5 modules; requires upstream RH @ c592e91e)
│   ├── RHBridge.lean
│   ├── PrimeEstimateFromRH.lean
│   ├── CompactApplied.lean
│   ├── SignedApplied.lean
│   └── Solution.lean
├── scripts/
│   └── verify_export.py            # Zero-dependency offline layout, closure, hygiene & receipt auditor
├── verification/                   # v2.0.0 full 63-module receipts + archived v1.0.0 receipts (see verification/README.md)
├── VERIFICATION.md                 # Exact build options, Tier 2 reproduction, and replay diagnostics
├── CITATION.cff
└── LICENSE                         # Apache-2.0
```

---

## Reproducing & Auditing

### Mode A — Conditional Direct-Coordinate Build (Mathlib Only, Standard Machine / CI)

Compiles all **58** Tier 1 conditional modules (`Challenge` + `HilbertPolya` + `Audit`), running `#hp_check_compact_routes`, `#hp_check_signed_routes`, `#hp_natural`, and `#print axioms`:

```bash
lake exe cache get
lake build
```

### Mode B — Offline Structure, Closure & Historical Receipt Audit (Zero Lean Required)

```bash
python3 -B scripts/verify_export.py
```

### Mode C — Applied RH Closure (`Applied/CompactApplied`, `Applied/SignedApplied`, `Applied/Solution`)

The five modules under `Applied/` import 26 upstream modules from `leanprover-community/riemann-hypothesis` at `c592e91eb8f41bfd149227c09460fae0c17bf3c5` (peak type-checking RAM ~84–88 GiB) and are excluded from `defaultTargets` and standard GitHub Actions runners. See [`VERIFICATION.md`](VERIFICATION.md) §4 for exact reproduction steps.

---

## Attribution & AI-Assisted Development Disclosure

Authored and directed by **Minh-Tue Vo** (`minhtuev@alum.mit.edu`), developed with assistance from large language model coding and theorem-proving agents (Claude, Codex, and Gemini) used for Lean proof drafting, static auditing, and verification packaging under human review. All 62 proof and audit modules (outside the untouched open specification statement at `Challenge.lean:77`) compile cleanly under Lean `4.36.0` with zero `sorry`s and standard axioms `[propext, Classical.choice, Quot.sound]` only (see [`verification/v2.0.0/README.md`](verification/v2.0.0/README.md)), within the explicit trust boundaries documented above and in [`VERIFICATION.md`](VERIFICATION.md).

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
