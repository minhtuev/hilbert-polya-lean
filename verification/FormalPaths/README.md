# What the separate compact theorem establishes

**[Directly Observed]** [Solution.lean](Solution.lean.txt) assigns the theorem `HilbertPolya.K1070.witness_from_projected` to the exact statement of `HilbertPolya.exists_hilbertPolyaCompact`. The name in the new namespace is `Solution.exists_hilbertPolyaCompact`. Its statement uses `type_of%` to obtain the type of the original theorem. Its proof uses the earlier witness. The reference to the original statement in the type is distinct from invoking its proof.

Lean accepted the file with only `propext`, `Classical.choice` and `Quot.sound` reported. The original declaration still contains its documented gap. The separate checked file is preserved here as text. It is outside the core library.

## Follow the proof

1. The [conditional theorem](../K1070/K1070Compact.lean.txt) explicitly supplies `k212Operator` on `k212Space`. It uses an earlier transfer through `k212ToCDUnitary` in proving the spectral property.
2. The [arithmetic adapter](../K365/JointK357.lean.txt) supplies the projected prime estimate using compiled comparison and window results. The [application](../JacobiJoint/JacobiJoint.lean.txt) gives this estimate to the conditional theorem.
3. [Solution](Solution.lean.txt) assigns that result to the target type. It introduces no new arithmetic estimate. The operator and Hamiltonian definition checks cover 34,589 and 53,062 names. They do not check the entire proof for use of the earlier transfer.

**[Structural]** The distinction between the exhibited operator and the proof of its spectrum matters. The exhibited operator is the prime construction. This proof of its spectrum uses the older Weil transfer. The [separate conditional direct argument](../DirectRevision/README.md) follows another route. Passing the present check proves no claim about that other proof's dependencies after applying the arithmetic.

## Reproduction and trust

The [log](joint.log) records two successful Lean invocations against the same compiled imports. The first reproduced the [previous application](../JacobiJoint/README.md) with output length 44,848 bytes and SHA-256 `51ca8fd365309e4f81b0ddb964fefb8714b6565a039bd67d12b3a26ac4538800`. The second produced 10,368 bytes with the [reported digest](receipt.json). The returned second object was matched to that digest before archiving these text records. The first object's comparison uses the fresh run's logged digest and the earlier physical file. The source, worker, log and closure agree with Kestrel's record at revision `4907a92`.

Run `python3 -B check-record.py.txt` in this directory with its siblings present. This checks the input records, output hashes, ordered checkpoints and individual axiom reports offline. It never runs the [archived worker](verify.py.txt).

**[Structural]** This is a checked application of cited arithmetic at the strength of RH. The upstream kernel replay is incomplete. Inferring an independently verified arithmetic proof or a release verdict from these two checks would be unjustified. M6 = NOT_TRIGGERED.
