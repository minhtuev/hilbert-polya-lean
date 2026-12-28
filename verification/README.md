# Verification receipts

## Corrections to the historical summaries

The original files inside each receipt folder remain unchanged. Both v3 logs report successful compilation **with warnings**. The zero-warning statements in the hash-bound summaries do not agree with the logs. Each log contains 164 source-location warning headers, 152 in the arithmetic bridge and 12 in Tier 1. The counts below describe the archived configuration.

| Record | Files | Printed axiom reports for the extensions and two wrappers |
| --- | ---: | ---: |
| [v3.1.0 compiler log](v3.1.0/full_90mod_v31.log) | 90 | 127 + 12 = 139 |
| [v3.0.0 compiler log](v3.0.0/full_88mod_v3.log) | 88 | 104 + 9 = 113 |

The files have a further 28 axiom reports each. These figures count printed reports. They do not count every proof in the import closure. See [the verification guide](../VERIFICATION.md) for the archived runs, current checks and incomplete independent replay. The phrase v1.0.0 in early files is a historical baseline label. It is not used here as a reference to a retrievable Git tag.

## Historical input lists

| Manifest | Files absent from that directory | What can be checked in this export |
| --- | --- | --- |
| [K508T](K508T/inputs.sha256) | `K508Target.lean`, `boundary.json`, `names.jsonl` | Recorded hashes and the preserved worker and output. The run stopped after starting ordinal 66. |
| [K1510](K1510/inputs-outputs.sha256) | `Solution.olean.bin`, `K1070DirectJoint.lean`, `proof-only.zip`, `objects.json` | [Direct source](DirectApplied/K1070DirectJoint.lean.txt) and [object index](DirectApplied/objects.json) are byte-identical copies of two inputs. The index records the original archive digest. |

A stored digest alone cannot establish possession of the missing bytes. The offline check rejects missing inputs outside the listed set. The two interrupted-run readers have expected exit status 3.

## Directory Index

| Folder | Scope | Status | Offline Checker |
| --- | --- | --- | --- |
| [v3.1.0](v3.1.0/) | 90 files with 139 selected extension and wrapper reports | Exit 0 with warnings, compiled imports | SHA256SUMS |
| [v3.0.0](v3.0.0/) | 88 files with 113 selected extension and wrapper reports | Exit 0 with warnings, compiled imports | SHA256SUMS |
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

Run both commands from the root of the export.

```bash
python3 -B scripts/verify_export.py
python3 -B scripts/test_verify_export.py
```
