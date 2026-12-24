# What the first direct proof check established

Private text record • K1428 • 22 December 2026 UTC

**[Directly Observed] The first run failed.** The [coordinate lemmas](K1070Coordinates.lean.txt) passed. Two modules failed in their own proofs. The remaining six stopped at imports. Neither comparison test ran. The earlier [combined result](../JacobiJoint/README.md) uses a different proof and remains unchanged.

## Run record

The [inputs](../SignedInputs.md) contain the [compact comparison](../DirectInputs.md), four files for the operator before arithmetic identification, the signed theorem and both comparison tests. Their bytes are preserved below, including the initial draft headers. All 49 precompiled prerequisites match the K1210 and K1394 records.

| File | What happened |
| --- | --- |
| [Coordinates](K1070Coordinates.lean.txt) | Exit zero. Compactness, self-adjointness, kernel, eigenspace and dimension lemmas under the coordinate hypotheses. |
| [Direct](K1070Direct.lean.txt) | Line 99. The projection of the second component receives an equality of natural number and Boolean pairs where Lean expects an equality of finite-index and Boolean pairs. |
| [DirectAudit](K1070DirectAudit.lean.txt) | Could not import Direct. |
| [Sign](K1070Sign.lean.txt) | Lines 45, 51, 52, 64 and 170. Rewriting adjoints, continuity and self-adjointness. Line 190 also leaves a complex norm coercion goal. |
| [Graded](K1070Graded.lean.txt) | Could not import Sign. |
| [Pair](K1070Pair.lean.txt) | Could not import Graded. |
| [Shifts](K1070Shifts.lean.txt) | Could not import Pair. |
| [DirectSigned](K1070DirectSigned.lean.txt) | Could not import Direct. |
| [SignedAudit](K1070SignedAudit.lean.txt) | Could not import DirectSigned. |

The [transcript](k1428.log) and [receipt](receipt.json) include diagnostics from failed modules. Seven axiom reports contain `sorryAx` after Lean recovered from errors. These reports cannot certify any theorem. Only the five definition checks and five axiom lists from the first module count here. Its compiled output had 1,004,784 bytes and SHA-256 `0642c37b44d1a1c9a1c2adcb94ae7419dcefb38562fe5bfab5d52f9cc83fb856`. The returned file matched the recorded size, digest and compiler header. It is omitted from this text set.

The [worker](worker.py.txt) terminated with status 2. The [closure note](closed.txt) records 114.6 seconds. The log and JSON have SHA-256 `043c96dcf7b18eb519de4142cd1510fe35abf26827b580f5e9b5cac0ebe74ffd` and `7dcb1f0d8470bec40b12ddd71ee42a0267c217f974c51c407508ee4a0ecf463e`, respectively.

## Rechecking the record

Run `python3 -B check-record.py.txt` in this folder. The [offline reader](check-record.py.txt) checks the [manifest](pins.json), [input list](inputs.sha256), earlier receipt hashes, source texts and the precise outcomes against both records. Keep the other verification folders beside this one. No compiler or network connection is needed.

**[Structural]** The result leaves open the dependency comparison between the two proofs. A successful revision would need the earlier proofs to trigger the detector, the new proofs to avoid the listed dependencies, and the positive markers and type comparison to pass. The estimate would still be an explicit hypothesis in this check. **M6 = NOT_TRIGGERED**.
