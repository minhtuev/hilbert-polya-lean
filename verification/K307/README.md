# The prime window estimate in Lean

**[Directly Observed] K307 passed on 21 December 2026.** Lean 4.36.0 accepted the original 888-line specialization in [IbisPrime.lean.txt](IbisPrime.lean.txt) against the compiled dependencies identified below. The declaration begins at line 861. The new file checked on its first attempt, without edits. This receipt records the run. Independent verification remains outstanding.

## What the declaration says

Write $\Lambda$ for the von Mangoldt function and $\gamma_E$ for Euler's constant. Put
$$
G(x) = \sum_{1\le n\le \lfloor x\rfloor}\Lambda(n)(x/n-1) - x\log x + (1+\gamma_E)x .
$$
There is a constant $c>0$ such that for every $0<\varepsilon<c$ and every starting point $y$, there exists $Y\ge y$ with
$$
G(x) \le x^{1/2+9\varepsilon}\qquad (Y\le x\le Y^{3/2}).
$$
The bound is one-sided. Restricting $y$ to $y\ge1$ yields the input on page 4 of [the operator paper](../../pdf/M4Operator.pdf).

**[Structural]** The checked declaration uses `Deduction.G`. The two equalities of [GzEq, lines 10–11](https://github.com/leanprover-community/riemann-hypothesis/blob/c592e91eb8f41bfd149227c09460fae0c17bf3c5/src/Development/AutomorphicArithmetic/PrimitiveCosets/GzEq.lean#L10-L11) identify it with `Formalism.Gz`. Unfolding that definition and `Sz` in [StatementOC](https://github.com/leanprover-community/riemann-hypothesis/blob/c592e91eb8f41bfd149227c09460fae0c17bf3c5/src/Formalism/StatementOC.lean) gives the sum above. The same equalities are used at line 859. [K357](../../../loop/reviews/2026-12-21_M4_finite_projection.md) gives the detailed projection at revision `f7f1c01`. Coupling this proposition to the local operator proof in one checked Lean environment is a further step.

## Reading the evidence

* [assist.log](assist.log) is the completed check. At seconds 1484–1489 it reports the restored files and the exact source digest. At second 1629 it reports Lean exit 0. The final result is `supplement exit 0`.
* [lean-output.txt](lean-output.txt) is the recovered compiler output. The logger printed the first 42,000 and last 7,000 characters of a 48,870-byte ASCII stream. Those pieces overlap by 130 matching bytes. Removing the marker and the duplicate bytes recovers all 48,870 bytes. There are 152 linter warnings for an unused name `O`, no errors and no placeholder warning. The file ends with the following line.

```text
'IbisPrime.window' depends on axioms: [propext, Classical.choice, Quot.sound]
```

* [receipt.log](receipt.log) records the compiler fingerprint and an earlier, redundant restore. The operator paused that process before it reached Lean. Its status 137 is from deliberately terminating the container after the other process passed. Only one Lean invocation in this container checked the file.
* The same CPU-only sandbox handled both restores. The resource limits were eight cores, 128 GiB and 2,700 seconds. The checking process reported 81,975,220 KiB peak child memory, about 78.2 GiB, and 140 seconds for the Lean step. The operator estimated approximately USD 0.85 for the job. The final billed cost was not checked.
* The room had reserved a single Lean slot. A separate local Lean process overlapped the remote check near the end. The two machines had separate workspaces. No local output supplied a proof to the remote process.

## Verification boundary

**[Structural]** The adapter imports 26 earlier modules. The selection and generator are in [K269 §4](../../../loop/reviews/2026-12-21_M4_upstream_cut.md) at local revision `2577c97`. K269 describes the omitted terminal theorems and the residual arithmetic dependencies. No final zero-location theorem was used as the premise of this specialization. The imported mathematics remains substantial.

The hashes check the identity of the compressed artifacts. They do not check every upstream proof term. Lean normally trusts imported compiled objects. The axiom report is relative to those objects and the toolchain. This run did not replay the upstream proofs in a fresh kernel, verify the complete local operator theorem, or pass the project-wide naturality and control gates. **M6 = NOT_TRIGGERED.**

## Reproducing the check

The archives are unnecessary for inspecting the local receipt. In this folder, `shasum -a 256 -c SHA256SUMS` checks the evidence against the included digest list. The integrity list is unsigned.

| Input | Pin |
|---|---|
| [Community source snapshot](https://github.com/leanprover-community/riemann-hypothesis/tree/c592e91eb8f41bfd149227c09460fae0c17bf3c5/src) | `c592e91eb8f41bfd149227c09460fae0c17bf3c5` |
| Source tree matched by the manifest | `612386007adebbfa6651fdca9b1ab8f560ab2722` |
| Published cache baseline | `d4663eed405af528c67a3b1213021373cf8c0a5c` |
| Lean 4.36.0 Linux compiler revision | `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Mathlib revision | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| SHA-256 of the compressed upstream module manifest | `0289e5c3d13cebb1dc45eda64ad73571dcf94fbb5a2b5b1799bd22b8825f4d0a` |
| SHA-256 of the sorted, newline-terminated source path list | `770ee72dff5fa19bd0a230f403b7347b16eb580a783ed4509ca25e8c1b3defd9` |

For an authorized independent check, the archived [single-pass worker](check.py.txt) specifies the public URLs, digest validation, extraction, library paths and Lean options. Use an isolated, disposable x86-64 Linux machine with Python 3.12, CA certificates, curl, tar and zstd. It should have sufficient disk and mapping limits for the entire dependency set. The observed container had 511 GiB free before the two restores. No credentials or repository checkout are required inside the container.

Place the worker and adapter together under their original names `check.py` and `IbisPrime.lean`, with `excluded.json` and `math.json.gz`. The single-pass command is `python3 -B -u check.py`. It expects a fresh `/tmp/k302` path, fetches the pinned public packages, verifies 149,237 upstream artifacts and 9,117 Mathlib and dependency artifacts, then invokes Lean. Allow enough time for a single-pass restore. The two-ended restore in the actual run was an optimization. [assist.py.txt](assist.py.txt) records that implementation for inspection only. It cannot launch a sandbox.

The worker set `LEAN_PATH` from its validated paths, put the pinned compiler on `PATH` and ran the following command.

```sh
lean -j4 --tstack=400000 -DmaxSynthPendingDepth=3 \
  -DautoImplicit=false -DrelaxedAutoImplicit=false \
  -o IbisPrime.olean IbisPrime.lean
```

This separate check never invokes a Lake build. No challenge file was edited.
