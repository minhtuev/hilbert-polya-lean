# `v3.0.0` Full 88-Module Lean `4.36.0` Verification Receipt

Complete isolated Linux Lean `4.36.0` (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) compilation and audit record across all **88 / 88** modules of `hilbert-polya-lean` covering all three intrinsic Hilbert–Pólya constructions (`PrimeJacobi`, `PrimeHamiltonian`, and `ModularEndpoint`).

## Summary Metrics

| Metric | Verified Value |
| --- | --- |
| Lean toolchain | `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)` |
| `mathlib4` pin | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (9,117 `.ltar` archives) |
| Upstream `riemann-hypothesis` pin (Tier 2 only) | `c592e91eb8f41bfd149227c09460fae0c17bf3c5` (149,237 `.ltar` archives) |
| Tier 1 modules compiled (Mathlib-only `LEAN_PATH`) | **81 / 81** (`1 Challenge + 52 HilbertPolya + 5 Audit + 10 ModularEndpoint + 13 PrimeHamiltonian`) |
| Tier 2 `Applied/` modules compiled | **7 / 7** (`RHBridge`, `PrimeEstimateFromRH`, `CompactApplied`, `SignedApplied`, `Solution`, `ModularEndpointApplied`, `PrimeHamiltonianApplied`) |
| Total modules compiled | **88 / 88** (`exit 0`, `0` errors, `0` warnings in extension/applied modules, `0` `sorryAx` outside `Challenge.lean:77`) |
| Extension + Applied theorems checked via `#print axioms` | **113 / 113** (standard axioms `[propext, Classical.choice, Quot.sound]` only) |
| Peak child RSS | `84.00 GiB` |
| Total wall time | `2,582.39 s` |

## Archived Files

- `full_88mod_v3.log`: Verbatim stdout/stderr from the isolated Linux run (including offline `verify_export.py`, per-module compilation timings, `#hp_natural`, `#hp_check_*`, and `#print axioms` outputs).
- `full_88mod_v3_summary.json`: Structured JSON summary with per-module timings, `.olean` SHA-256 digests for all 7 `Applied/` modules, and key audit outputs.
- `SHA256SUMS`: SHA-256 manifest pinning `full_88mod_v3.log`, `full_88mod_v3_summary.json`, and `README.md`.
