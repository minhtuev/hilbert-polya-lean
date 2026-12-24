# The direct proof for the signed prime Hamiltonian

**[Directly Observed]** The [single-file check](signed_square.log) for K1557 passed. It used 51 compiled inputs with the same hashes as the [previous signed check](../SignedPair/README.md). The [six source sections](pins.json) are from revision `d780a3f8b0150004027f75c99d2aff507752f6f3`. Only the [square and inverse argument](K1070Pair.lean.txt) changed. The proof now works with a general operator before specializing to the prime construction. Two lemmas use a local limit of 1,600,000 heartbeats.

## The exact scope

**[Structural]** For every input sequence the [raw spectral theorem](K1070Shifts.lean.txt) establishes self-adjointness, finite multiplicities, a real spectrum consisting of eigenvalues and a compact inverse for every shift off the spectrum, including the shift by i. The [paired equations](K1070Pair.lean.txt) relate the compact operator to the signed one. The [direct comparison](K1070DirectSigned.lean.txt) identifies the spectrum with the zeros, with the order statement guarded by the nontrivial-zero condition. This last comparison takes `K230.PrimeSumEstimate` as a hypothesis.

**[Directly Observed]** The [type and dependency check](K1070SignedAudit.lean.txt) compared the exact statement of the earlier theorem to the direct proof with the same premise. Both traversals reported zero unresolved names and zero nonstandard dependencies.

| Declaration | Declarations visited | Matches for the earlier transfer |
| --- | ---: | ---: |
| Earlier `K1070.both_forms` | 70,632 | 67 |
| Direct `K1070.same_signature` | 70,443 | 0 |
| `Raw.raw_spectrum` | 54,358 | 0 |
| `Raw.prime_pair` | 54,266 | 0 |
| `Direct.resolvent_pair` | 54,163 | 0 |

The last three searches also excluded the estimate and the conversion from it to spectral data. The [transcript](signed_square.log) contains all 24 named naturality reports and all 20 requested axiom reports, including repeated checks. Only the three standard axioms were allowed. The source files retain their draft comments as originally submitted.

## Rechecking the record

The [integrated source](JacobiSigned.lean.txt), [receipt](receipt.json), [worker](worker.py.txt) and [closure record](closed.txt) are preserved. The 2,864,392-byte Linux output was checked against its compiler header and full SHA-256 at capture. Binaries are outside this collection. Run `python3 -B check-record.py.txt` with the other verification folders alongside this directory. The [offline reader](check-record.py.txt) rebuilds the source from the six sections and checks the names, results and controls. It performs no compilation.

The earlier attempts remain archived. This receipt does not supply the arithmetic estimate, replay all imported declarations or certify either of the two separate preprints.
