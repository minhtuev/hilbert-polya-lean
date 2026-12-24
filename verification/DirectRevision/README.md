# Direct spectral comparison for the compact Jacobi operator

Private verification record • K1454 and K1466 • 22 December 2026 UTC

**[Directly Observed] The direct compact comparison passed. The signed comparison remains open in this record.** The first three modules compiled. One rewrite in the fourth module failed and the last five could not import their prerequisites. The [overall transcript](k1466.log) ends with worker exit 2. The [receipt](receipt.json) records separate results, and the [closure note](closed.txt) gives 201.8 seconds for the entire operation.

## What the compact proof does

**[Structural]** Supply the one-sided estimate `K230.PrimeSumEstimate`. The [coordinate argument](K1070Coordinates.lean.txt) and [Jacobi argument](K1070Direct.lean.txt) identify the compact operator, including the eigenspace dimension required by the target. The new witness uses `k212Operator` just as the [earlier applied proof](../JacobiJoint/README.md) does. The change concerns how the spectral claim is proved.

**[Directly Observed]** The [detector](K1070DirectAudit.lean.txt) follows the types and values of reachable constants, including proof terms. It requires the old proofs to reach both the transfer and Weil resolvent and the new proofs to reach eight coordinates and counting lemmas. It checks for missing and nonstandard dependencies at every root. All four tests passed.

| Root in HilbertPolya.K1070 | Declarations reached | Named transfer matches | Unresolved | Nonstandard |
| --- | ---: | ---: | ---: | ---: |
| compact_statement | 66,693 | 32 | 0 | 0 |
| witnessed | 66,694 | 32 | 0 | 0 |
| Direct.compact_statement | 65,911 | 0 | 0 | 0 |
| Direct.witnessed | 65,912 | 0 | 0 | 0 |

The three successes together account for seven definition reports and twelve axiom reports including repeats. The operator definition check reached 34,589 constants. The theorem reports contain only the three allowed axioms. The [offline reader](check-record.py.txt) checks the exact names in each module.

**[Structural]** Zero matches excludes these specific dependencies. The imported arithmetic modules still place Weil definitions in the environment. A finite name test cannot exclude arbitrary renamed constructions. These direct declarations have the estimate as a hypothesis. K1394 supplies the arithmetic proof to the older comparison in a separate run. Applying it to the new one requires an additional check to record the full proof path.

## Signed proof

The [sign proof](K1070Sign.lean.txt) stopped at line 51 while rewriting multiplication by a negative linear map. The subsequent reports of `sorryAx` on two declarations exclude this module. [Graded](K1070Graded.lean.txt), [Pair](K1070Pair.lean.txt), [Shifts](K1070Shifts.lean.txt), [DirectSigned](K1070DirectSigned.lean.txt) and [SignedAudit](K1070SignedAudit.lean.txt) stopped at imports. This run provides no result on the signed route. **M6 = NOT_TRIGGERED**.

## Preservation and checks

The [first run](../DirectJacobi/README.md) is unchanged. Ibis revised the projection at `654783f` and the sign proof at `25870f3`. The [source and import manifest](pins.json) and [entry list](inputs.sha256) describe exactly 58 inputs totaling 73,632,660 bytes. The other seven sources, including both detectors, and all 49 objects were identical. The three returned binaries matched their compiler headers, sizes and hashes. Binaries are excluded from the reading set.

| Record | SHA-256 |
| --- | --- |
| Input archive | `1816e816206e654dbccfe8865409e1268abe3591234ca67854a51da3097cd036` |
| Manifest | `e1a178c279f6a63f6c931f912c8e9cd3957e5b0d1e1ab7309d5d49c1577868a1` |
| [Worker text](worker.py.txt) | `d331ae06859be4d874d4daec21b52852beea7150703c092dae4c5b37fd720d8e` |
| Transcript | `4838960f53ac707a5c187578e8367f1d63b8ed072b3d0f872cfd2ace032fbc88` |
| Receipt | `32e8fbdb9685791faad691ed3d495a0b15203a064fb7c1accf97e578dc8ce03b` |

With the adjacent verification folders intact, run `python3 -B check-record.py.txt` from this directory. It checks source and report consistency without invoking Lean. It does not replay the imported declarations or recheck omitted binary bytes.
