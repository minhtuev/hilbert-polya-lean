# From the finite prime estimate to both operator statements

Private Lean verification record · K365 and K414 · 21 December 2026

**[Directly Observed] The joint check exited 0 against compiled imports.** The [complete transcript](joint.log) has SHA-256 `6d19fa255aee4d6d5c5f7c364a4bab7287cb80d4011ff7030e30af17c4e2a246`. See its last 15 lines, the [exact joint source](JointK357.lean.txt) and the [conditional probe](LocalProbe.lean.txt).

| Run within the same disposable Linux environment | Seconds in Lean | Peak child RSS reported in KiB | Outcome |
| --- | ---: | ---: | --- |
| Local implication and two candidate definitions | 8.5 | 8,693,488 | Passed |
| Arithmetic adapter | 78.1 | 81,960,772 | Passed, 152 unused-variable warnings about `O` |
| Joint theorem | 56.2 | 85,424,616 | Passed |

The peak column is the high-water mark for children so far, measured after each command. The final peak is approximately 81.47 GiB. Selberg operated a single CPU-only sandbox, closed after [1,680.6 seconds](closed.txt) including setup. Requested resources were eight CPU cores and 128 GiB of RAM with a 192 GiB RAM ceiling. The observed duration at the [standard list rates](https://modal.com/pricing) gives approximately $0.65 for requested CPU and memory, or $0.89 if the memory limit is used throughout. Actual billing may differ, including any ancillary costs.

## What was checked

The three declarations are in the namespace `HilbertPolya.K230`. Each reports exactly `propext`, `Classical.choice` and `Quot.sound`.

* `projected_estimate` gives the finite von Mangoldt sum with the same one-sided exponent and the same quantifiers as the paper. It specializes the two equalities in `UpperTheory.Comparison₂.Gz_eq` and the bound `IbisPrime.window`.
* `joint_from_arithmetic` gives the compact specification for `weilCDResolvent`, the strip-guarded unbounded specification for `weilCDHamiltonian`, the identity $(H^2+I/4)K=I$ on every vector and nonnegativity of the Weil form on the prescribed tests.
* `compact_from_arithmetic` has the same existential type as the named open compact target. Its proof applies the local implication to `projected_estimate`. It does not invoke the open theorem.

The strict `#hp_natural` checks reported no forbidden dependencies on either **operator definition**, examining 34,568 constants for the compact operator and 33,823 for the Hamiltonian. They ran both before and after the external import. The comparison uses zeta and proves the critical-line implication explicitly. Naturality of the operators is a different test from independence of the proof of the arithmetic estimate.

## Inputs and reproduction

1. The project checkout is `61883f5474d9f5ae9936c7d2847d919d5eba4152` **plus** the [signed-bound source snapshot](ChallengeK230SignedCertified.lean.txt) under the module name `ChallengeK230SignedCertified.lean`. That file was uncommitted in this snapshot. It carries the K396 repair of K331. The different draft `ChallengeK230SignedBound.lean` is excluded. All 28 source hashes appear in [pins-local.json](pins-local.json), together with byte counts and binary hashes for the artifacts actually used.
2. Use the pinned Lean 4.36.0 and Mathlib toolchain. For a fresh reproduction, check the source pins, compile the 28 project imports in dependency order on their library base with both implicit flags disabled and produce their ordinary module objects. See the repository's K366 local replay record at `db16da9`. The included [packaging source](pack.py.txt) describes the exact allowlist, validation and deterministic ZIP layout. The original 28-member archive had 18,132,311 bytes and SHA-256 `5762197cef8b885c038e41f1f5a98c83f5e92fc580bec2184fcd173adc318102`. A different compiler environment can change object bytes. A new archive must be recorded as a distinct reproduction.
3. The [arithmetic adapter](IbisPrime.lean.txt) is unchanged from [K307](../K307/README.md). It imports 26 modules directly. The worker verifies SHA-256 digests for the Lean distribution, a public cache manifest, 9,117 Mathlib and supporting library archives, and 149,237 external arithmetic archives. The public source is the [community development](https://github.com/leanprover-community/riemann-hypothesis/tree/c592e91eb8f41bfd149227c09460fae0c17bf3c5/src). The exclusions in [excluded.json](excluded.json) and the hashes in [math.json.gz](math.json.gz) are the inputs to the dependency restoration.
4. The [worker source](verify.py.txt) records the exact commands, search paths and failure checks. The three Lean inputs are the files in this folder without their final `.txt` suffix. The dedicated worker consumes these files, the two public-cache index files and the checked proof-only archive. A fresh Linux environment with substantial RAM, disk, mapped-file limits and public cache access is necessary. No paid launcher, credentials or compiled objects are distributed here.
5. [proof-outputs.json](proof-outputs.json) records the five outputs copied back and checked byte-for-byte by size and SHA-256 against the log. They total 1,803,152 bytes. The core joint object has SHA-256 `0d132cf5d8bd45d787033045aa22592b291e966f7d03ff4f463359578be5f520`. Ibis independently matched the five returned artifacts with the transcript and confirmed that the 28 local inputs match K366.

## Trust boundary

**[Structural]** This check used precompiled library and project imports. K366 replayed the project argument over a preloaded Lean and Mathlib base. A replay from an empty kernel of the entire reachable dependency graph is a separate operation. The imported `Challenge` module contains its documented open declaration. The reported axiom sets omit `sorryAx`. The reachability test is designed to reject both that axiom and the named open theorem explicitly.

**[Conjectural]** An independent human derivation of the arithmetic estimate and the repository's release decision remain outside this receipt. This is a private result with a separate theorem name. No edit has been made to `Challenge.lean`. **M6 = NOT_TRIGGERED**.

For integrity checking, run `shasum -a 256 -c SHA256SUMS` inside this folder. Binary hashes are identifiers for comparison with the original run. They do not substitute for reconstructing the proofs.
