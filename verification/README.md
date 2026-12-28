# Verification Receipts (`v3.1.0`, `v3.0.0`, `v2.0.0` & Historical `v1.0.0`)

- **[`v3.1.0/`](v3.1.0/README.md) (Latest Full 90-Module Build):** Complete exit-`0` Lean `4.36.0` build and verification receipts across all **90 / 90** modules (`83` Tier 1 Mathlib-only including `ModularEndpoint` (11, with `ZetaScatteringInner`) and `PrimeHamiltonian` (14, with `ConcreteBandedOperator`) + `7` Tier 2 `Applied/` including upgraded `ModularEndpointApplied` and `PrimeHamiltonianApplied`; `139` extension+applied theorems verified with `0` warnings and standard axioms only, `CD = 0`, peak RSS `84.00 GiB`, wall time `2,813.01 s`).
- **[`v3.0.0/`](v3.0.0/README.md) (Prior Full 88-Module Release):** Complete exit-`0` Lean `4.36.0` build and verification receipts across all **88 / 88** modules (`81` Tier 1 Mathlib-only including `ModularEndpoint` (10) and `PrimeHamiltonian` (13) + `7` Tier 2 `Applied/` including `ModularEndpointApplied` and `PrimeHamiltonianApplied`; `113` extension+applied theorems verified with `0` warnings and standard axioms only, `CD = 0`, peak RSS `84.00 GiB`, wall time `2,582.39 s`).
- **[`v2.0.0/`](v2.0.0/README.md) (`PrimeJacobi` Baseline Release):** Complete exit-`0` Lean `4.36.0` build and route-separation verification receipts for all **63 / 63** refactored modules (`58` Tier 1 Mathlib-only + `5` Tier 2 `Applied/`; `19/19` Tier 1 + `18/18` Tier 2 assertions passed, `CD = 0`, peak RSS `84.01 GiB`, wall time `2,384.04 s`).
- **Historical `v1.0.0` baseline folders below:** Preserve the immutable SHA-256-pinned text verification receipts from the initial **`v1.0.0`** baseline release (tagged `v1.0.0` on `main`). Because the `v1.0.0` receipt manifests pin exact pre-refactor filenames (`K212*`, `K230*`, `K1070*`, `IbisPrime.lean.txt`, `JacobiSigned.lean.txt`) and development run logs verbatim, those historical filenames and internal development labels appear inside the archived `.txt` and `README.md` files here and are intentionally left unmodified so every `SHA256SUMS` manifest and offline checker remains verifiable.

## Directory Index

| Folder | Scope | Status | Offline Checker |
| --- | --- | --- | --- |
| `v3.1.0/` | Full 90-module build (`Challenge`, `HilbertPolya`, `Audit`, `ModularEndpoint` + `ZetaScatteringInner`, `PrimeHamiltonian` + `ConcreteBandedOperator`, `Applied`; 139 extension+applied theorems) | **PASS** (Tier 1 Mathlib-only; Tier 2 compiled imports) | `SHA256SUMS` |
| `v3.0.0/` | Full 88-module build (`Challenge`, `HilbertPolya`, `Audit`, `ModularEndpoint`, `PrimeHamiltonian`, `Applied`; 113 extension+applied theorems) | PASS (Tier 1 Mathlib-only; Tier 2 compiled imports) | `SHA256SUMS` |
| `extensions-phase4/` | Earlier 84-module extension milestone (87 extension+applied theorems) | PASS (Tier 1 Mathlib-only; Tier 2 compiled imports) | `SHA256SUMS` |
| `extensions-phase23/` | Earlier 16-module analytic extension milestone (68 theorems) | PASS (Mathlib-only) | `SHA256SUMS` |
| `extensions-phase1/` | Initial 8-module extension milestone (31 theorems) | PASS (Mathlib-only) | `SHA256SUMS` |
| `v2.0.0/` | Full 63-module `v2.0.0` build (`Challenge`, `HilbertPolya`, `Audit`, `Applied` including `SignedApplied`) | **PASS** (Tier 1 Mathlib-only; Tier 2 compiled imports) | `SHA256SUMS` |
| `K307/` | Initial upstream RH bridge (`IbisPrime.lean`) compilation against `c592e91e` | PASS (compiled imports) | `SHA256SUMS` |
| `K365/` | Earlier applied joint closure (`JointK357.lean`) | PASS (compiled imports) | `SHA256SUMS` |
| `K496/` | Receipt auditor for the interrupted `K508` empty-kernel replay | Incomplete (exit `3` expected) | `CheckReceipts.py.txt` |
| `K508/` | Full empty-kernel replay progress of the earlier `K365` proof (`597,981 / 1,491,852`, exit `137`) | Incomplete (exit `3` expected) | `ReadProgress.py.txt` |
| `K508T/` | Targeted 74-declaration batch-769 fresh-kernel check (`0–65` OK in `9.2 s`; worker exit `128` at `#66 segment_nu_nu`) | Incomplete (diagnostic) | `inputs.sha256` |
| `K1070/` | Conditional compact & signed legacy transfer baseline (Mathlib only) | PASS | `check-record.py.txt` |
| `JacobiJoint/` | Applied legacy transfer joint check | PASS (compiled imports) | `check-record.py.txt` |
| `FormalPaths/` | Earlier `Solution.lean` via legacy transfer route (superseded by `K1510`) | PASS (compiled imports) | `check-record.py.txt` |
| `DirectJacobi/` | Early direct-coordinate compact build & `K1070Sign` narrow-import check | Diagnostic / partial | `check-record.py.txt` |
| `DirectRevision/` | Conditional direct-coordinate compact `CD = 0` audit (Mathlib only) | PASS | `check-record.py.txt` |
| `DirectApplied/` | Applied direct-coordinate compact `CD = 0` audit (`1,492,283` constants) | PASS (compiled imports) | `check-record.py.txt` |
| `K1510/` | Applied `Solution.exists_hilbertPolyaCompact` matching `Challenge.lean:77` via `type_of%` (`CD = 0`, `0` `sorry`) | PASS (compiled imports) | `inputs-outputs.sha256` |
| `SignedRevision/` | Intermediate direct signed iteration | Diagnostic | `check-record.py.txt` |
| `SignedPair/` | Intermediate direct signed pair iteration | Diagnostic | `check-record.py.txt` |
| `SignedSquare/` | Conditional direct-coordinate signed unbounded `CD = 0` proof + 3 raw unconditional checks (Mathlib only; also preserves the 6 modular `.lean.txt` sources unpacked in `v2.0.0`) | PASS | `check-record.py.txt` |

Run all offline manifest and receipt checks from the repository root with:

```bash
python3 -B scripts/verify_export.py
```
