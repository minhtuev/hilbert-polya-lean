# A conditional check of the prime Jacobi operator

Private verification record for K1070 • initial source set K1210 • 21 December 2026

**[Directly Observed]** This folder preserves the **inputs** selected for nine single-file checks. It does not certify any of those nine results. Each proof source is an exact text copy, including its original draft header. The folder contains no compiled objects.

## What success would establish

**[Structural]** The common premise is `h : K230.PrimeSumEstimate`. The compact step [K1070Compact](K1070Compact.lean.txt) passes `fun _ => wp23 h` to the earlier comparison theorem. That step discharges the diagonalization requirement for the specific Jacobi operator. It also displays a witness of the target type. The final step [K1070Signed](K1070Signed.lean.txt) packages the compact and unbounded statements with both resolvent identities, including their domain conditions, in `both_forms`. It requires both the compact step and the independent graph and square-root steps.

The check takes the one-sided estimate as a hypothesis. It does not import the external arithmetic library or the earlier joint proof. It does not replay all imported declarations, amend the open target or remove the need for the separate review gates. **M6 = NOT_TRIGGERED**.

## Source identity

**[Directly Observed]** The source revision is `f6f2934f4a948d0905840a385ed9a9a07279e2c8`. The [independent source table](review-manifest.md) was prepared by Ibis at revision `7cb6f8d`. I compared the source path, Git blob, SHA-256 and project imports for all fifteen review files. All matched. The twelve direct project sources outside that sequence matched too.

The [complete list](pins.json) records each module, its local dependencies, source and input hashes and the intended order. The input archive has 49 entries and SHA-256 `14a46b3163dbb335db597e4f80e13f0429de0f707fd2bd4d75b1d7179333ad02`. Its size is 24,715,459 bytes. Every entry was reread and checked against [the entry hashes](inputs.sha256). These hashes refer to the launch inputs before compilation. The separate `SHA256SUMS` in this folder covers the files included for the reader.

* The 28 compiled objects from the earlier local implication match [the K365 source and object hashes](../K365/pins-local.json). The untracked [signed estimate source](../K365/ChallengeK230SignedCertified.lean.txt) matches that snapshot as well.
* The other 12 compiled inputs are `ChallengeK230Resolvent`, `ChallengeK230ElemRect`, three `HilbertPolya.K212` modules, `ChallengeK212Bridge` and the six previously checked K1070 files through `K1070Samples`. The six corresponding source copies matched byte for byte. Matching a compiled file to a recorded hash identifies the file. It does not independently reconstruct its proof from source.
* Nine inputs are plain Lean sources. Their order, omitting the common `K1070` prefix, is Walks, Chain, Basis, Cyclic, Data, Compact, Graph, Root and Signed. Graph and Root can be tested even if the compact branch fails. The listed hashes apply to the original bytes, with no headers removed.

## Reading the result

The pinned Lean version is 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The pinned Mathlib revision is `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The cache index contains 9,117 entries. The exact index and Linux release archive hashes are in `pins.json`.

A successful execution should show nine separate zero exit statuses, 21 axiom reports and two naturality checks. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Check both that the right theorem was elaborated and that no proof used the open target. A report for an earlier module does not certify a later one. In particular, distinguish the compact conclusion from the graph transfer and from the entire signed statement.

**[Directly Observed]** No command in the source and dependency comparison invoked Lean, launched a sandbox or altered the checkout’s compiled imports.
