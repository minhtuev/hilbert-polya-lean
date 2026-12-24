# Checking the Jacobi operator in its own coordinates

Private source record • Compact comparison • 22 December 2026 UTC

**[Directly Observed]** The conditional compact proof in [K1070](K1070/README.md) uses a unitary transfer to the Weil construction. The three source texts below propose to count the eigenspace dimensions on the Jacobi space directly. This sheet records the inputs and the checks that would distinguish those routes. It reports no compilation result.

## Sources

All three drafts have their original bytes at revision `c0f29cceed3f46cc5cee95ff0a9a35d2e199602d`. The individual source hashes below are Git blob identifiers.

| Position | File | Blob | Bytes |
| ---: | --- | --- | ---: |
| 1 | K1070Coordinates.lean | `feb35db43bf8ae4bafd868626fd6a09b829e9255` | 12,333 |
| 2 | K1070Direct.lean | `f6c3b92efba5183c558260bd09aed772899d3dba` | 9,913 |
| 3 | K1070DirectAudit.lean | `f69c5d8ca13dc0904f01c02499aed47d45660fa8` | 3,077 |

Each source is the corresponding full text file under `loop/reviews/2026-12-21_K1070_`, with suffix `direct_coordinates.lean.txt`, `direct_compact.lean.txt`, or `direct_dependencies.lean.txt`. The source names in the table are the planned Lean module names, including their file extensions.

**[Directly Observed]** The local handoff uses exactly 44 compiled prerequisites and three source files with 70,087,819 uncompressed bytes in all. The local object selection comes from the [third set of inputs](K1070/run3-pins.json) and [third receipt](K1070/run3-receipt.json). The three drafts were checked against the recorded Git revisions. Every selected binary matches its SHA-256, length, format and Lean revision. The package carries no copy of the external arithmetic library or `JointK357`.

| Item | SHA-256 |
| --- | --- |
| Proof archive | `881cc2d5a06860ef2cace3caeb08f7b77840b2f4d9ded9105c13583f9db93dea` |
| Source and import manifest | `5778125035fd28d28d5cde68de0726f2e57f62736c865c2b53c0775cbf73b9a5` |
| Entry list | `f968b29ace8351cdefc24af2e9dd5d439a4a0348aba6eed79580c8aaf16027bb` |
| Mathlib archive index | `601dc72f0c835021feed88d457458bccbd61c22cf679130275d3d2cb8fd06fcc` |

## What imports alone establish

**[Directly Observed]** I compared the ordered local imports parsed from all 49 prerequisite sources with the earlier manifest, then traced the three new source headers. The counts include the requested module itself and exclude standard library and Mathlib modules.

| Root | Local modules | Contains the transfer module | Contains WeilGNSOperator |
| --- | ---: | --- | --- |
| K1070Coordinates | 5 | No | No |
| K1070Direct | 44 | No | Yes |
| K1070DirectAudit | 47 | Yes | Yes |

The coordinate lemmas use the grade isometry, the operator definition, the form resolvent and the naturality checker. The second module uses `K1070Data`, whose chain through Samples, Constant, Levels, the arithmetic assembly and the theta equation reaches the earlier explicit formula. That gives access to the Weil operators. It does not establish that a proof term uses them. Importing `K1070Compact` into the third module deliberately makes the older transfer available for comparison.

## What a pass requires

**[Structural]** Use Lean 4.36.0 and the pinned Mathlib revision, both implicit-variable settings false. Check the sources in the table order under the same environment. Confirm the strict checks for the five generic coordinate lemmas and the operator, plus all twelve axiom lists across these files. The only accepted dependencies among axioms are `propext`, `Classical.choice`, and `Quot.sound`.

The last source traverses both types and values, including theorem proofs. Both older roots must reach the transfer unitary and the earlier Weil resolvent. Both direct roots must reach all eight required coordinate and counting declarations, with zero hits on the listed exclusions. All four roots must include the actual Jacobi operator and have zero missing or nonstandard dependencies. Each must report a successful route check. Zero hits on the older proofs invalidate the detection control.

**[Conjectural]** Acceptance of the direct proofs is open in this input record. Even a pass is a test of the named dependencies. It cannot exclude arbitrary renamed copies. The arithmetic estimate is still explicit, and a separate argument is needed for the signed generator. **M6 = NOT_TRIGGERED**.
