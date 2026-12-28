# Verification & Offline Audit Guide

This document specifies the exact toolchain pins, elaboration options, six-library architecture, `v3.1.0` 90-module, `v3.0.0` 88-module, and `v2.0.0` 63-module verification receipts, Tier 2 reproduction procedure, and replay diagnostics for `hilbert-polya-lean`, alongside the historical `v1.0.0` verification receipts archived under [`verification/`](verification/README.md).

## 1. Exact Toolchain & Dependency Pins

| Component | Exact Pin |
| --- | --- |
| Lean toolchain | `leanprover/lean4:v4.36.0` (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) |
| Linux Lean release tarball | `lean-4.36.0-linux.tar.zst` (SHA-256 `2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb`) |
| `mathlib4` | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (9,117 `.ltar` cache archives) |
| Upstream `riemann-hypothesis` (Tier 2 `Applied/` only) | `c592e91eb8f41bfd149227c09460fae0c17bf3c5` (149,237 `.ltar` modules, ~4.37 GB compressed) |
| Compiler options | Tier 1 (`lake build`): `autoImplicit = false`, `relaxedAutoImplicit = false` from `lakefile.toml`, plus `--tstack=400000`. Tier 2 (`Applied/`): same plus `-DmaxSynthPendingDepth=3` (configured in `lakefile.toml` for `Applied` and passed to standalone `lean`) |
| `maxHeartbeats` | Lean's default `200000` globally (no global override in `lakefile.toml` or on the command line). Set in source only where needed: `Applied/RHBridge.lean` `4000000` file-wide and `2000000` for one declaration (below its file-wide value); `Applied/CompactApplied.lean` and `Applied/SignedApplied.lean` `20000000` for the transitive route-traversal command; `HilbertPolya/DirectSpectrum/Pair.lean` `1600000` for two declarations. Upstream `riemann-hypothesis` modules are used as prebuilt `.olean` archives built by upstream with its own `maxHeartbeats = 4000000` (its `lakefile.toml` at `c592e91e`), and are not re-elaborated here |
| Other elaboration options | `Applied/RHBridge.lean` sets `synthInstance.maxHeartbeats 200000` file-wide (Lean's default is `20000`), and `genInjectivity false` and `genSizeOfSpec false` for one declaration. No other `set_option` appears in the tracked sources apart from `autoImplicit false` and `relaxedAutoImplicit false` |
| Accepted axioms | `propext`, `Classical.choice`, `Quot.sound` only |

## 2. Six-Library Architecture (90 Modules Total)

1. **`Challenge` (1 module, frozen verbatim):**
   `Challenge.lean` at repo root, byte-for-byte identical to `v1.0.0` (SHA-256 `17bf22934909c28bc61d56d826bd1e0f7d6b760b50e5ab295daa366fa1d6730b`), preserving its single documented open `sorry` at line 77. Note that `IsHilbertPolyaUnbounded` (`Challenge.lean:58–68`) lacks an `IsNontrivialZero` guard at trivial zeros and is vacuously unsatisfiable; the signed Hamiltonian theorems therefore target the corrected `IsHilbertPolyaUnboundedStrip` (`HilbertPolya/Analytic/WeilExplicitFormula.lean:752`).
2. **`HilbertPolya` (52 modules, Tier 1 Mathlib-only core for Construction I — *Prime Jacobi*, Hexagon `2612.07052v1`):**
   - `HilbertPolya/PrimeJacobi/` (4): `Naturality`, `CompactOperator`, `Hamiltonian`, `GradeUnitary`
   - `HilbertPolya/PrimeEstimate/` (12): `PrimeRamp`, `ThetaKernel`, `ThetaODE`, `ThetaPositive`, `ThetaTransform`, `LaplaceIdentity`, `ElemRect`, `CrossingIdentity`, `Commutator`, `Resolvent`, `SignedCertified`, `Assembly`
   - `HilbertPolya/Analytic/` (16): `ZeroSummability`, `HorizontalBound`, `RectResidue`, `WeilTestTransform`, `WeilExplicitFormula`, `WeilPositivityEquiv`, `TierABridge`, `WeilForm`, `ArchimedeanPositivity`, `ArchKernZetaBounds`, `FiniteLPositivity`, `PrimeEngagingPositivity`, `FormResolvent`, `SchurCertificate`, `WeilGNSOperator`, `WeilUnboundedOperator`
   - `HilbertPolya/DirectSpectrum/` (20): `Levels`, `Growth`, `Contour`, `Residue`, `Constant`, `Samples`, `Root`, `Walks`, `Chain`, `Cyclic`, `Basis`, `Graph`, `Data`, `Coordinates`, `CompactTheorem`, `Sign`, `Graded`, `Pair`, `Shifts`, `SignedTheorem`
   - Strictly zero imports from `Audit`, `Applied`, or upstream `Development.*`.
3. **`Audit` (5 modules, Tier 1b Mathlib-only route-separation checks):**
   `LegacyBridge`, `LegacyCompactControl`, `LegacySignedControl`, `CompactAudit` (`#hp_check_compact_routes`), `SignedAudit` (`#hp_check_signed_routes`). Direct proofs score `CD = 0`, while legacy controls score `CD > 0`.
4. **`ModularEndpoint` (11 modules, Tier 1 Mathlib-only formalization for Construction III — *Modular Scattering Normal Endpoint*, Hexagon `2612.07064v1`):**
   `Sylvester`, `ObliqueProjection`, `EssentialWall`, `SpectralEndpoint`, `PolarTransport`, `BlockDecoupling`, `PolarInterpolation`, `DuhamelConvergence`, `DyadicPathAssembly`, `ModelSpaceBridge`, `ZetaScatteringInner`. Strictly zero imports from `Audit`, `Applied`, or upstream `Development.*`.
5. **`PrimeHamiltonian` (14 modules, Tier 1 Mathlib + `HilbertPolya` formalization for Construction II — *Banded Prime-Form Hamiltonian*, Hexagon `2612.07477v1`):**
   `RotationStencil`, `PowersStormer`, `NewtonPeeling`, `FiniteGroupReduction`, `JacksonSeparation`, `SiteConfinement`, `TauberianSmoothing`, `WaveTraceBridge`, `FiniteProgram`, `LimitOperator`, `WaveTraceConverse`, `BandedAssembly`, `SpectralEquivalences`, `ConcreteBandedOperator`. Strictly zero imports from `Audit`, `Applied`, or upstream `Development.*`.
6. **`Applied` (7 modules, Tier 2 — requires upstream `riemann-hypothesis @ c592e91e` on `LEAN_PATH`):**
   `RHBridge` (uses Lean 4.36 `module` / `public import` / `@[expose]` to interoperate with upstream `.olean` archives), `PrimeEstimateFromRH`, `CompactApplied`, `SignedApplied` (with `type_of%` conclusion matching), `Solution` (proving `type_of% @HilbertPolya.exists_hilbertPolyaCompact`), `ModularEndpointApplied`, and `PrimeHamiltonianApplied`.

## 3. Running the Offline Audit Suite

```bash
python3 -B scripts/verify_export.py
```

Verifies all 90 `.lean` files, zero internal ticket/agent leaks, comment-stripped import resolution, DAG acyclicity, layer separation, `tomllib`-parsed `lakefile.toml` root coverage, untouched `Challenge.lean`, zero unauthorized `sorry`/`admit`/`axiom`, the `v3.1.0` 90-module receipt (`verification/v3.1.0/`), the `v3.0.0` 88-module receipt (`verification/v3.0.0/`), intermediate extension receipts, the `v2.0.0` 63-module receipt (`verification/v2.0.0/`), all 13 historical `v1.0.0` `SHA256SUMS` manifests and replay pins, all 11 historical offline receipt readers, and privacy/hygiene scans.

## 3b. Verified `v3.1.0` (90-Module), `v3.0.0` (88-Module) & `v2.0.0` (63-Module) Build Summaries

- **`v3.1.0` Full 90-Module Build (`verification/v3.1.0/`):** Clean end-to-end Lean `4.36.0` build of all **90 / 90** modules on isolated Linux (`8` vCPU, `128` GiB RAM request, peak child RSS `84.00` GiB, wall time `2,813.01 s`), compiling **83 / 83** Tier 1 Mathlib-only modules (adding `PrimeHamiltonian.ConcreteBandedOperator` and `ModularEndpoint.ZetaScatteringInner`) and **7 / 7** Tier 2 `Applied/` modules (`139` extension + applied theorems checked via `#print axioms`, `0` errors, `0` warnings across all extension/applied modules, `0` `sorryAx` outside `Challenge.lean:77`, standard axioms `[propext, Classical.choice, Quot.sound]` only); full verbatim logs, structured timings, `.olean` digests, and SHA-256 checksums are archived in [`verification/v3.1.0/`](verification/v3.1.0/README.md).
- **`v3.0.0` Full 88-Module Build (`verification/v3.0.0/`):** Clean end-to-end Lean `4.36.0` build of all **88 / 88** modules on isolated Linux (`8` vCPU, `128` GiB RAM request, peak child RSS `84.00` GiB, wall time `2,582.39 s`), compiling **81 / 81** Tier 1 Mathlib-only modules and **7 / 7** Tier 2 `Applied/` modules (`113` extension + applied theorems checked via `#print axioms`); archived in [`verification/v3.0.0/`](verification/v3.0.0/README.md).
- **`v2.0.0` 63-Module Baseline (`verification/v2.0.0/`):** Clean end-to-end Lean `4.36.0` build of all **63 / 63** `PrimeJacobi` modules (`58` Tier 1 + `5` Tier 2 `Applied/`, `19/19` Tier 1 + `18/18` Tier 2 assertions passed, `CD = 0`, peak child RSS `84.01` GiB, wall time `2,384.04 s`); archived in [`verification/v2.0.0/`](verification/v2.0.0/README.md).

## 4. Reproducing Tier 2 Applied Checks (`Applied/`)

To run `Applied/CompactApplied.lean`, `Applied/SignedApplied.lean`, and `Applied/Solution.lean` on a Linux host with ≥128 GiB RAM (observed peak RSS ~84–88 GiB):

1. Build Tier 1 (`lake exe cache get && lake build`) using Lean `v4.36.0` (`611c117b`).
2. Stage the precompiled `.olean` archives of `leanprover-community/riemann-hypothesis` at commit `c592e91eb8f41bfd149227c09460fae0c17bf3c5` (the community RH cache published at `https://rh-cache.taucetiproject.org` alongside the November 2026 Lean FRO / community RH verification; exact manifest SHA-256 `0289e5c3…` and fetch logic are archived in [`verification/DirectApplied/verify.py.txt`](verification/DirectApplied/verify.py.txt)).
3. Export `LEAN_PATH` containing the staged upstream `.olean` directory, Mathlib's `.lake/packages/*/.lake/build/lib/lean`, and `.lake/build/lib/lean`, and compile the seven `Applied/` modules in topological order (`Applied/RHBridge.lean`, `Applied/PrimeEstimateFromRH.lean`, `Applied/CompactApplied.lean`, `Applied/SignedApplied.lean`, `Applied/Solution.lean`, `Applied/ModularEndpointApplied.lean`, `Applied/PrimeHamiltonianApplied.lean`):
   ```bash
   for mod in Applied/RHBridge Applied/PrimeEstimateFromRH Applied/CompactApplied Applied/SignedApplied Applied/Solution Applied/ModularEndpointApplied Applied/PrimeHamiltonianApplied; do
     lean -j1 -R . -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 --tstack=400000 \
       -o ".lake/build/lib/lean/${mod}.olean" "${mod}.lean"
   done
   ```
4. Confirm `#hp_natural`, `#print axioms`, `#hp_check_compact_applied_*`, and `#hp_check_signed_applied_*` all pass with `unresolved=0`, `nonstandard=0`, `CD=0`, standard axioms `[propext, Classical.choice, Quot.sound]`, and zero `sorryAx`.

## 5. Empty-Kernel Replay Caveat

All passing applied checks verify against SHA-256-pinned precompiled `.olean` archives (upstream `riemann-hypothesis` at `c592e91e` was built by upstream with `maxHeartbeats = 4000000`). Two separate from-scratch kernel replay diagnostics are archived in [`verification/`](verification/README.md): an initial broad replay targeting an earlier joint proof verified 768 batches (`597,981 / 1,491,852` declarations, 40.1%) before sandbox termination with exit `137` at batch 769 (no single declaration named); a subsequent targeted fresh-kernel check (archived under [`verification/K508T/`](verification/K508T/README.md)) confirmed `base-absent 74/74` and replayed ordinals `0–65` in `9.238 s` (`stages_equiv` took `5,785 ms`), after which RSS grew to ~245 GiB under a 256 GiB sandbox limit on upstream ordinal `#66` (`GlobalTheory.segment_nu_nu`, `LanglandsQuotientOfSpehTypeProductIsL.lean:19–20`) and the worker exited `128` at `7,055.9 s` with no OOM event (cause unproven). Follow-up diagnostic runs outside this export showed that a one-token source rewrite on `#66` (`(rfl : Δ.len = Δ.len)`) passes in ~5 s and allows `#66`–`#70` to replay before hitting a 34 GiB RSS cap on a second upstream declaration, `#71` (`GlobalTheory.speh_quotient_isL`, with a slow step localized at `exact hN i`); default-heartbeat (`200000`) timeouts on `#66` or `#71` say nothing about upstream's own `4000000`-heartbeat build. Accordingly, full from-scratch fresh-kernel replay of the 1.49M-declaration applied closure remains **incomplete** and is reported transparently as a caveat.
