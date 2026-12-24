# Rechecking the joint proof from an empty Lean kernel

Private verification record · K496 checker, K497 packaging and K508 operation

**[Directly Observed] The fourth joint replay ended incomplete.** The [sandbox status](closed.txt) is 137. It records no cause and no rejection of a theorem. The final comparison and type checks have no recorded verdict.

The run loaded 160,809 modules, collected 1,491,858 reachable declarations including 1,260,504 theorems, and reported only `propext`, `Classical.choice` and `Quot.sound`. After six initialization entries, the [worker log](replay.log) confirms 768 batches covering 597,981 of 1,491,852 scheduled declarations (40.1%). The last checker line begins batch 769. Its 769 entries are excluded from that count.

The [collector output](../K508/entrypoint.log) includes two input verification lines, the entire saved worker log and nine additional progress samples. Its last sample is at 23,893 worker seconds with RSS 414,770,864 kB (about 395.6 GiB). A read-only poll saw the sandbox running at 23,902.6 elapsed seconds and status 137 at 24,084.5. The later collection poll recorded 24,294.3. Poll times do not pinpoint the exit or identify what ended the process. RSS and a sandbox memory limit measure different things.

The collector emitted no sealed checker file, log chunks or final `K497_END` record. We retain only the three actual logs. The record checker below returns **3** on the sandbox status before parsing a complete joint outcome. A [separate progress check](../K508/README.md) verifies the saved partial batch sequence. Neither procedure runs Lean.

## Which statements the checks cover

The [K365 joint source](../K365/JointK357.lean.txt) names three roots in the namespace `HilbertPolya.K230`. The first is `projected_estimate`. The second, `joint_from_arithmetic`, gives the compact and unbounded operator statements, the inverse identity and positivity of the Weil form on the stated tests. The third, `compact_from_arithmetic`, has the type of the original compact target. The check uses that target's statement. Its proof is excluded.

**[Directly Observed]** The [local trial](K496-local.log) passed with 65,714 reachable declarations, 51,382 of them theorems, and 86 batches in 124.511 seconds of checker time. Read its first five and last four lines together. In this mode the four roots are conditional statements in `ChallengeK230Assembly`. The tested compact type has the extra premise `PrimeSumEstimate`. This trial therefore supplies no independent proof of the estimate.

**[Structural]** The [checker source](K496Replay.lean.txt) is the content of `scripts/k230_replay_batched.lean` at project commit `a3b6720`. It uses Lean 4.36.0. Old-style `K388` log labels are retained for the common checks. The new schedule records use `K496`.

1. Collect the transitive declaration dependencies of the selected statements, including proof terms. Reject the named open target, `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, unsafe and partial declarations, and any axiom outside the three allowed stock declarations. The designated joint run also checks the originating modules of the arithmetic inputs.
2. Start with zero constants and no quotient initialization. Check equality and the four quotient primitives first. This accounts for the six entries outside the batches.
3. Schedule the other declarations in module order with their dependencies. The target size of 768 is a scheduling goal. A dependency group can take a batch beyond that size. Each kernel extends the preceding one, with the previous results retained. No unverified imported declaration is loaded into that kernel as a shortcut.
4. After the last batch, compare every selected entry to its source. Check that the open declaration is absent. Recheck the expected types by inserting test theorems in the resulting kernel and require rejection of a wrong type. A batch count alone cannot establish success.

## Materials and trust boundary

[inputs.json](inputs.json) contains the original nine file digests in canonical compact JSON. Its exact SHA-256 is `b39ab2a1d667ac8a429f7e039821232875086cf343c3e78695e825f12028d083`. The 28 project module pins, two joint module sources, library indices and compiled joint output digests are in [K365](../K365/README.md). K365 also records the pinned community arithmetic revision. [K307](../K307/README.md) describes the earlier specialization.

The [worker snapshot](replay.py.txt) records the input checks, serial archive restoration and validation of the joint schedule and final receipt. The original launcher and collector had SHA-256 digests `a91fe04621154312bb5fbfe789bd905b86aa9a2f99e3c86d4d93444b5b0500c6` and `952abbb01768356cc962e6888f9bb25f75582ae607788675ea1f15e50e46fbe4`. This bundle omits cloud access details and the precompiled archives. Hashes compare bytes. They cannot establish the mathematical meaning of an imported statement or the integrity of a compiler by themselves.

## Checking the files offline

After checking the distribution against a trusted copy, open a terminal in this folder with the sibling folders available. Run the [record checker](CheckReceipts.py.txt) using Python 3.9 or later.

```
python3 -B -I CheckReceipts.py.txt
```

The SHA-256 of this copy of the script is `e34c89840543e320f5e3319b9bf4c829edfa861274b36c136ed391ed7ef3daa7`. The checker reads the adjacent records and never runs the recorded programs. The first 229,143 bytes of the worker log are pinned at their observed digest through batch 691 and the start of 692. A success requires all four outcome records. When present, the short terminal record is the unique complete line beginning with `K497_END` from the saved collector output.

| Exit | Meaning |
| --- | --- |
| 0 | The script reports a consistent joint receipt. |
| 1 | A required check failed or an input could not be read. |
| 2 | Joint outcome files are still missing. |
| 3 | A recorded exit or failure indicates an interrupted attempt. |
| 64 | Help or incorrect usage. No checks completed. |

For a complete outcome the program compares the seals, selected input links, the two copies of the checker transcript, ordered batch counts, some seed labels, timing constraints and terminal results. A printed module name can be truncated after 160 characters. The log does not name every checked declaration. This procedure does not rerun Lean, inspect omitted binaries, validate the full collector output, or authenticate the origin of any file.

## Earlier attempts without a verdict

| Attempt | Last evidence | What stopped |
| --- | --- | --- |
| [K461](K461-restore.log) | 122,700 archives verified and unpacked | The four-job archive extractor received SIGSEGV. The kernel check had not started. |
| [K477](K477-partial.log) | 800,000 dependencies collected | The session ended before collection finished. Only a partial log is available. |
| [K491](K491-partial.log) | 1,491,858 declarations identified, equality and quotient checked | The operator reported exit 137. The log contains no final receipt. The cause is undetermined. |

**[Directly Observed]** The room record reports a brief separate local Lean check during the earlier K491 run. It was stopped. The later K508 run began after that overlap had ended. The earlier K307 report describes a separate overlap. These events should be retained when assessing adherence to the single-process rule.

**[Conjectural]** This evidence package leaves the original declaration in `Challenge.lean` open. The project-wide validation, independent review and release gates are separate. **M6 = NOT_TRIGGERED**.
