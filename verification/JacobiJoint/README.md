# Combining the arithmetic and Jacobi proofs

Private single-file check • K1231, K1244 and K1394 • 22 December 2026 UTC

**[Directly Observed] Lean accepted the two applications against compiled imports.** The [joint source](JacobiJoint.lean.txt) takes the arithmetic proof from [K365](../K365/README.md) and supplies it to the conditional Jacobi proof from [K1210](../K1070/README.md). The [transcript](joint.log) records exit zero from Lean and the worker. This check used the earlier Weil transfer. The [compact](../DirectInputs.md) and [signed](../SignedInputs.md) comparisons in the Jacobi coordinates have separate inputs.

## What follows mathematically

**[Structural]** In the namespace `HilbertPolya`, the argument of `K1070.both_forms` and of `K1070.witnessed` is `K230.PrimeSumEstimate`. The earlier declaration `K230.projected_estimate` has that type. The application supplies the following results.

* `K1070.both_from_projected` states the compact and signed results for the two Jacobi definitions, including both inverse identities, full spectrum and compact shift inverses.
* `K1070.witness_from_projected` gives the existential in the exact compact target type under a separate name. Its proof supplies the Jacobi operator. After collapsing whitespace the result type agrees with that of the open declaration in `Challenge.lean`. The declaration in the repository still has its original proof gap.

The construction uses no list of zeros. In the comparison the conditional compact proof passes through the Weil resolvent. The arithmetic proof is external. This record makes no claim about the independent arithmetic question, a fresh replay or an in-place proof. **M6 = NOT_TRIGGERED**.

## Evidence from the saved files

**[Directly Observed]** Ibis prepared the source in revision `5033e5f5586efb8edab439e3065215c85864aa5c`. The 1,200 bytes in its final Lean block, including the trailing newline, have SHA-256 `be43b0987813d044abf43c46fc4f9ea0768789cefb00a7fd0b42bcb41c3a9f44`. The two result types match the corresponding successful conditional declarations, excluding the hypothesis supplied in the applications.

The [object table](objects.json) records 53 files and 75,349,176 uncompressed bytes. Their proof-only ZIP has 25,329,277 bytes and SHA-256 `e5d63e6f8b733b078fe85acf7aa93827199e8da5269de4eda340d5543b336c9e`. The compiled files themselves are outside this text record.

| Origin | Files | Check |
| --- | ---: | --- |
| [K1210 run 3 inputs](../K1070/run3-pins.json) | 40 | The 28 shared object files compare byte for byte against the original K365 archive. |
| [K1210 run 3 outputs](../K1070/run3-receipt.json) | 9 | Sizes and SHA-256 match the receipt and the [successful transcript](../K1070/run3.log). |
| [K365 outputs](../K365/proof-outputs.json) | 4 | The arithmetic adapter, its two companion objects and the joint theorem object match the [arithmetic transcript](../K365/joint.log). |

The [worker text](verify.py.txt) specifies one source check with both implicit-variable options disabled. All 48 intermediate archive counts and byte totals agree with the earlier arithmetic run. The worker restored 9,117 Mathlib files from its archive index and 149,237 external archives. This text record contains no launcher or compiled outputs.

## What the run established

**[Directly Observed]** The operator and Hamiltonian definition checks found no forbidden dependencies among 34,589 and 53,062 constants, respectively. Both theorem reports list only `propext`, `Classical.choice`, and `Quot.sound`. The definition checks apply to the operators. The comparison theorems intentionally refer to the zeta function.

Lean took 116.7 seconds and reported a child peak of 85,453,416 KiB. The [elapsed time at closure](closed.txt) was 1,006.3 seconds including setup. The returned object had 44,848 bytes. Its Lean version, compiler commit, size and digest were checked against the inputs and log. The [receipt](receipt.json) records the following hashes.

| Item | SHA-256 |
| --- | --- |
| Transcript | `b287eada7f82e0f6c27779657f2f227703fed0b008b565486ccd83d04f564fb5` |
| Returned object | `51ca8fd365309e4f81b0ddb964fefb8714b6565a039bd67d12b3a26ac4538800` |
| Target source at comparison | `17bf22934909c28bc61d56d826bd1e0f7d6b760b50e5ab295daa366fa1d6730b` |

## Recheck the text record

Run `python3 -B check-record.py.txt` in this folder with the adjacent `K365` and `K1070` folders intact. The [reader](check-record.py.txt) checks manifests, compares the two conclusions with prior statements, reconstructs the 53 input records and checks the reports against the log. It runs offline. It cannot recheck the omitted binary bytes or the proof terms inside imported declarations. The [full replay](../K508/README.md) concerns an earlier proof graph and remains incomplete.
