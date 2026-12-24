# A failed direct check of the signed operator

**[Directly Observed]** The [one-file check](JacobiSigned.lean.txt) failed. The old signed transfer and the direct proof have matching statement types. The direct proof still contains errors. No compiled file was accepted or recovered from this run. The [conditional compact check](../DirectRevision/README.md) remains a separate result.

## What was checked

The [manifest](pins.json) identifies 49 compiled files shared with the [earlier application](../JacobiJoint/README.md) and the two successful coordinate and compact outputs of the [second direct check](../DirectRevision/receipt.json). All 51 files were compared with the corresponding bytes before recording this result. The six remaining source texts came from revision `48f61f8fc906a8ad5a9ed8d8550d217afdeca190`. Only [the first](K1070Sign.lean.txt) differs from that earlier attempt.

External imports were moved to the top in order of first appearance. The six bodies follow in named sections, with their original declarations, option settings and checks. Compiling them together lets later parts print diagnostics even after an early error. It does not establish that each separate module compiles. The [offline reader](check-record.py.txt) reconstructs the combined file byte for byte and checks the [worker log](k1477.log), [result](receipt.json) and [closure](closed.txt).

## Reading the errors

| Observation | Consequence |
|---|---|
| The three initial checks of the average, grading form and raw tail each give only standard axioms. | The earlier sign issue no longer occurs in this elaboration. |
| The first failures occur at combined lines 441 and 457 in the [graded proof](K1070Graded.lean.txt). The [pair proof](K1070Pair.lean.txt) also reports errors beginning at line 499. | Subsequent declarations may use error recovery. |
| Eleven of twenty axiom reports contain `sorryAx`. Two further invalid reports include `compact_properties` or its qualified form without `sorryAx`. | Counting reports or searching the source for admission tokens is insufficient. |
| The old proof reaches 67 transfer names among 70,632 visited. The direct proof reaches zero among 70,057 and has one nonstandard dependency. | The control detects the transfer. The direct result fails the dependency test. |

**[Structural]** The first unjustified step would be to use the failed grading or compactness proof as a theorem. The direct signed route is `BLOCKED_AT_OBSTRUCTION` at these proof obligations. The earlier signed transfer and the separate [compact conclusion](../DirectRevision/README.md) have their own evidence. This check adds no proof of the arithmetic input, no fresh replay and no release decision. M6 = NOT_TRIGGERED.

Run `python3 -B check-record.py.txt` inside this directory with its sibling records present. The reader verifies the recorded evidence using the Python standard library. It does not run Lean or download any object.
