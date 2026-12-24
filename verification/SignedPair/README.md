# The direct signed check after the two repairs

**[Directly Observed]** The [combined source](JacobiSigned.lean.txt) failed. The [worker](worker.py.txt) recorded no accepted object. The [grading](K1070Graded.lean.txt) and [pair](K1070Pair.lean.txt) sections are the only changes from the [previous attempt](../SignedRevision/README.md). The 51 compiled inputs, all four other bodies and the declared tests stayed the same.

In the [transcript](k1521.log), `graded_properties` and `compact_properties` now report standard axioms and satisfy the definition tests over 53,312 and 53,379 names. The first remaining failure is a deterministic computation limit at the declaration of `half_square`, combined line 639. Its two immediate consumers fail with an unknown constant. Ten of the twenty axiom reports then list unapproved dependencies, even though none of these ten lists spells out `sorryAx`. The dependency test itself finds a nonstandard dependency.

| Check | Result |
| --- | --- |
| Exact signed statement comparison | Passed |
| Earlier transfer control | 67 matches in 70,632 declarations |
| Direct signed proof | Zero matches in 70,166 declarations and one nonstandard dependency |
| Required raw dependency checks | Zero of three passed |

**[Structural]** The first unjustified step would be to use the missing `half_square` theorem. The direct signed route remains `BLOCKED_AT_OBSTRUCTION` at this proof obligation. The [direct compact application](../DirectApplied/README.md) does not use this failed file. M6 = NOT_TRIGGERED.

Run `python3 -B check-record.py.txt` with sibling records present to reconstruct the source, match the [receipt](receipt.json) and verify the failure. This is a text check. It does not launch Lean or replay compiled inputs.
