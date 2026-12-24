# `v2.0.0` Full 63-Module Verification Receipt (Lean `4.36.0`)

This directory archives the complete, exit-`0` Lean `4.36.0` compilation and route-separation verification receipts for the refactored `v2.0.0` four-library module tree (`Challenge`, `HilbertPolya`, `Audit`, `Applied`) built from source on isolated Linux (`x86_64-unknown-linux-gnu`, 8 vCPU, 128 GiB RAM request / 192 GiB limit).

## Verified Build Metadata

| Field | Value |
| --- | --- |
| Source tree commit (`refactor/public-review`) | `63e26a75529d43812933b6ca55d4cdbdc8ef74af` (all 63 `.lean` modules unchanged between `63e26a7` and `v2.0.0` release commit) |
| Lean compiler | `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)` |
| Lean release tarball SHA-256 | `2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb` |
| `mathlib4` cache | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (9,117 `.ltar` archives, `460,999,207` compressed bytes) |
| Upstream `riemann-hypothesis` cache (Tier 2 only) | `c592e91eb8f41bfd149227c09460fae0c17bf3c5` (manifest `0289e5c3d13cebb1dc45eda64ad73571dcf94fbb5a2b5b1799bd22b8825f4d0a`, 149,237 `.ltar` archives, `4,369,526,970` compressed bytes) |
| Compiler flags | Tier 1 (58 modules, Mathlib-only `LEAN_PATH`): `-DautoImplicit=false -DrelaxedAutoImplicit=false --tstack=400000`. Tier 2 (`Applied/`, 5 modules): same plus `-DmaxSynthPendingDepth=3` |
| Modules compiled | **63 / 63** (`58` Tier 1 + `5` Tier 2), `0` errors, `0` `sorryAx` outside frozen `Challenge.lean:77` |
| Assertions passed | **19 / 19** Tier 1 CI assertions + **18 / 18** Tier 2 applied assertions |
| Peak child RSS / Total wall time | `84.01 GiB` / `2,384.04 s` |

## Summary of Audited Proof Outputs

- **Conditional Compact (`Audit.CompactAudit`, Mathlib only):**
  - Legacy positive control (`old=true`): `visited=66,693`, `CD=32` (`compact_statement`) and `visited=66,694`, `CD=32` (`witnessed`).
  - Direct coordinate route (`old=false`): `visited=65,911`, `unresolved=0`, `nonstandard=0`, **`CD=0`** (`Direct.compact_statement`) and `visited=65,912`, `unresolved=0`, `nonstandard=0`, **`CD=0`** (`Direct.witnessed`).
- **Conditional Signed Unbounded (`Audit.SignedAudit`, Mathlib only):**
  - `exact signed type comparison passed`.
  - Legacy positive control (`old=true`): `visited=70,632`, `CD=67` (`both_forms`).
  - Direct coordinate route (`old=false`): `visited=70,444`, `unresolved=0`, `nonstandard=0`, **`CD=0`** (`same_signature`).
  - Raw unconditional checks: `Raw.raw_spectrum` (`54,028` names), `Raw.prime_pair` (`54,051` names), `Direct.resolvent_pair` (`53,948` names).
- **Applied Compact (`Applied.CompactApplied` & `Applied.Solution`, compiled upstream imports):**
  - `Applied exact target type check passed`.
  - Direct compact route (`old=false`): `visited=1,492,283`, `unresolved=0`, `nonstandard=0`, **`CD=0`**.
  - `Solution.exists_hilbertPolyaCompact : type_of% @HilbertPolya.exists_hilbertPolyaCompact` depends only on `[propext, Classical.choice, Quot.sound]`.
- **Applied Signed Unbounded (`Applied.SignedApplied`, compiled upstream imports):**
  - `Applied exact signed conclusion check passed` and `Applied exact application Direct.both_forms to PrimeEstimate.projected_estimate passed`.
  - Legacy positive control (`old=true`): `visited=70,632`, `CD=67`.
  - Direct signed route (`old=false`): `visited=1,492,589`, `unresolved=0`, `nonstandard=0`, **`CD=0`**.
  - `HilbertPolya.DirectSpectrum.Direct.both_from_projected` depends only on `[propext, Classical.choice, Quot.sound]`.
- **Operator Naturality (`#hp_natural`):**
  - `HilbertPolya.PrimeJacobi.primeJacobiCompact`: no forbidden dependencies (`34,589` constants checked).
  - `HilbertPolya.PrimeJacobi.primeJacobiHamiltonian`: no forbidden dependencies (`53,062` constants checked).

## Trust-Boundary Reminder

Tier 1 (`58` modules) compiles from source against Mathlib alone. Tier 2 (`Applied/`, `5` modules) type-checks against SHA-256-pinned precompiled `.olean` archives of `leanprover-community/riemann-hypothesis @ c592e91e` (which Lean trusts on import without re-checking from an empty kernel). Independent from-scratch fresh-kernel replay of the ~1.49M-declaration applied import closure remains incomplete; see [`VERIFICATION.md`](../../VERIFICATION.md) §5.

## Files

- `full_63mod_v2.log` — Complete verbatim stdout/stderr log of the 63-module build and audit run.
- `full_63mod_v2_summary.json` — Structured per-module timings, `.olean` sizes and SHA-256 digests, and verbatim audit outputs.
- `SHA256SUMS` — SHA-256 digests for all files in this directory (verified automatically by `python3 -B scripts/verify_export.py`).
