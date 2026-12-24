# The prime Jacobi operator in Lean

Private verification record • K1070, K1184 and K1210 • 22 December 2026 UTC

**[Directly Observed] The third run passed all nine files with one arithmetic premise.** See the [worker log](run3.log), [receipt](run3-receipt.json), [source and import hashes](run3-pins.json) and [complete input list](run3-inputs.sha256). The successful revision is `6456e71b49cad1d2df97316e23574e5bcb79bc0a`. The 21 axiom reports on that run list only `propext`, `Classical.choice` and `Quot.sound`. No declaration in this check resolves the open target in place. **M6 = NOT_TRIGGERED**.

## The exact implication

**[Structural]** The premise `h : HilbertPolya.K230.PrimeSumEstimate` is the one-sided finite prime sum bound. The declarations below belong to `HilbertPolya.K1070`.

* [wp23](K1070Data.lean.txt) proves the diagonalization and order data for this specific Jacobi matrix. The matrix comes from prime samples and a continued fraction. Its definition uses no list of zeros.
* [compact_statement and witnessed](K1070Compact.lean.txt) give the compact specification of `K212.k212Operator` and the corresponding existential with the same **conclusion** as the project target. The binder `include h` retains the premise in each theorem. This establishes WP5a. WP5b would apply the second theorem to the external proof of the estimate.
* [graph_signed and both_forms](run3-K1070Signed.lean.txt) give the graph comparison and the simultaneous compact and signed results. They include both inverse identities with domains for applying the unbounded operator twice, the strip-guarded order statement, the full spectral equivalence and compact inverses for regular shifts. See the [graph transfer](K1070Graph.lean.txt) and [square root](run3-K1070Root.lean.txt).
* The dependency checks concern the **operator definitions**. They found no forbidden dependencies among 34,589 constants for `k212Operator` and 53,062 for `k212Hamiltonian`. The comparison proof does use zeta. In particular, `ChallengeK212Bridge.lean` lines 338–348 and 377–386 transfer the compact specification by a unitary to the Weil model after establishing the Jacobi data. This comparison occurs downstream of the definition.

## Which checks met in Lean?

**[Directly Observed]** The earlier [K365 check](../K365/README.md) established `K230.projected_estimate` against compiled imports and used it with the Weil construction. The [joint source](../K365/JointK357.lean.txt) and [transcript](../K365/joint.log) are separate. All 28 shared object hashes and source hashes agree with [that record](../K365/pins-local.json). The [full replay](../K508/README.md) remains incomplete.

**[Directly Observed]** A [later run](../JacobiJoint/README.md) checked `K1070.witnessed K230.projected_estimate` and `K1070.both_forms K230.projected_estimate` together in the namespace `HilbertPolya`. The [transcript](../JacobiJoint/joint.log) and [receipt](../JacobiJoint/receipt.json) apply to a separate source file and compiled imports. The [coordinate proofs](../SignedInputs.md) use a different comparison.

## What changed

| Run | Revision | Outcomes for nine sources | Worker time | Reports on successes |
| --- | --- | --- | ---: | ---: |
| [1](run1.log) · [receipt](run1-receipt.json) | f6f2934 | 3 passed, 3 failed, 3 skipped | 131.11 s | 7 |
| [2](run2.log) · [receipt](run2-receipt.json) | f36ad5f | 8 passed, Signed failed | 138.88 s | 19 |
| [3](run3.log) · [receipt](run3-receipt.json) | 6456e71 | All 9 passed | 145.70 s | 21 |

**[Directly Observed]** Walks, Chain and Graph succeeded on the first run. Ibis revised Basis, Cyclic and Root. The second run reached the compact result. Its failed Signed file produced two error-recovery reports containing `sorryAx`. They carry no evidence for the signed result. Only Signed changed for run 3. The last log includes linter and deprecation warnings. All nine exit statuses are zero. Selberg reported all three CPU sandboxes terminated, with total elapsed times of 142.7, 148.3 and 158.4 seconds respectively.

## Reconstructing the successful source set

The [initial record](InitialScope.md) and [preflight table](review-manifest.md) refer to revision f6f2934. Keep the original names except for the following four **complete replacement files** from run 3. Omit the prefix `run3-` and suffix `.txt` to recover the module names.

| Replacement | Other nine-file sources to leave unchanged |
| --- | --- |
| [Basis](run3-K1070Basis.lean.txt) | [Walks](K1070Walks.lean.txt), [Chain](K1070Chain.lean.txt) |
| [Cyclic](run3-K1070Cyclic.lean.txt) | [Data](K1070Data.lean.txt) |
| [Root](run3-K1070Root.lean.txt) | [Compact](K1070Compact.lean.txt) |
| [Signed](run3-K1070Signed.lean.txt) | [Graph](K1070Graph.lean.txt) |

Use the order in [run3-pins.json](run3-pins.json). The six earlier K1070 source files through Samples are unchanged. Their compiled objects, among the 40 inputs, were used as imports. The launch archive has SHA-256 `347575f27dfee434eb39276075cf2a5d77ad5440dfb1a6327f80bdf5da734b2f`. This folder preserves text sources with their original draft headers, logs and checksums. The binary inputs and compiled outputs are excluded.

## Checking the record offline

Run `python3 -B check-record.py.txt` inside this directory with the sibling K365 folder present. The [reader](check-record.py.txt) checks the file inventory, the three receipts against their logs, the changed files, the Git blob identifiers, the shared import hashes, the reported output hashes and bytes, the axiom lists and the two dependency messages. During collection I also compared the successful outputs directly against their compiled files. The reader checks consistency of the archived evidence. It neither invokes Lean nor attests to an independent replay.
