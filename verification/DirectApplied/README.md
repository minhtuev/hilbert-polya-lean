# The compact witness after applying the arithmetic

**[Directly Observed]** The [direct application](K1070DirectJoint.lean.txt) passed against compiled imports. It proves the compact spectral property for the prime operator and separately supplies the existential witness. The theorem `HilbertPolya.K1070.Direct.witness_from_projected` has the exact expression and universe parameters of `HilbertPolya.exists_hilbertPolyaCompact`. The checked proof uses the direct construction. The original declaration is unchanged.

## How the proof uses the primes

The [coordinate proof](../DirectRevision/K1070Coordinates.lean.txt) computes the eigenspace dimension in the prime model. The [compact proof](../DirectRevision/K1070Direct.lean.txt) uses the one-sided prime estimate to identify the levels and their orders. Its existential theorem explicitly supplies the prime operator. The [arithmetic adapter](../K365/JointK357.lean.txt) obtains that estimate from two compiled results. The new step applies the estimate directly to each conditional theorem.

The [full transcript](joint.log) checks the bodies of both applications and an earlier application for comparison. It reports only `propext`, `Classical.choice` and `Quot.sound` for each new theorem. The operator definition passed its separate test over 34,589 declarations.

| Roots of the dependency check | Visited | Unresolved | Nonstandard | Matches for the transfer |
| --- | ---: | ---: | ---: | ---: |
| Earlier conditional witness | 66,694 | 0 | 0 | 32 |
| Pair of direct applications, including the arithmetic | 1,492,283 | 0 | 0 | 0 |

The second count is a union, with shared dependencies counted once. The checker required the actual prime operator, the coordinate dimension and order results, the arithmetic estimate, its comparison step and both external input names. It rejected a dependency on the original open declaration. The positive control had to find the earlier transfer. Eight specified name fragments and four named markers define the transfer exclusion in the [source](K1070DirectJoint.lean.txt). The original [Solution file](../FormalPaths/Solution.lean.txt) follows the older route.

## What the comparison settles

**[Structural]** The named Weil transfer is absent from the applied compact proof under this traversal. This strengthens the [conditional check](../DirectRevision/README.md). It does not remove the arithmetic input, which has the strength of RH. The dependency count is not a count of fresh kernel replays. The [external replay](../K508/README.md) is incomplete. Neither the signed direct proof nor a release decision follows from this result. M6 = NOT_TRIGGERED.

## Reading the record offline

The [object list](objects.json) includes 53 earlier files unchanged and two outputs of the direct argument. All 55 were checked against the archive, and the returned 567,376-byte object was matched to the transcript by length, Lean version, compiler revision and SHA-256. Its digest is `d2001c265d4200ba2ab55860071c7748b34248d0c6929f71095732eb9fdf895d`.

Run `python3 -B check-record.py.txt` in this directory with the sibling records present. This compares the text, manifests and [receipt](receipt.json), including the two individual axiom reports, the three application messages and both dependency summaries. It does not execute the [archived worker](verify.py.txt), load any compiled object or access the network.
