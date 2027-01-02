# Verification guide for the v3.3.0 Lean sources

The verified v3.3.0 Lean source commit is `5f0ea1c4390a131296b173ba8a6c8ff9fcd88e84` (the seven unchanged `Applied/*.lean` files retain their [v3.1.0](https://github.com/minhtuev/hilbert-polya-lean/tree/v3.1.0) compilation receipts from `01ba5404c3c774b57f16cdaa35344ea9e63ffd41`). This guide distinguishes a source check, an archived compiler run, selected comparator checks and an independent replay starting from a fresh kernel. Only the first three have successful records within the scopes below.

## 1. Source and dependencies

| Pin | Value |
| --- | --- |
| Toolchain | `leanprover/lean4:v4.36.0`, compiler commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| [Linux release archive](https://github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-linux.tar.zst) | SHA-256 `2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb` |
| [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| [Arithmetic library](https://github.com/leanprover-community/riemann-hypothesis/tree/c592e91eb8f41bfd149227c09460fae0c17bf3c5) | `c592e91eb8f41bfd149227c09460fae0c17bf3c5`, used by the seven Applied files |
| Allowed axioms in proof reports | `propext`, `Classical.choice`, `Quot.sound` |

The [Lake configuration](lakefile.toml) disables both forms of automatic implicit arguments. It sets no global heartbeat override. Selected declarations use local settings. In particular, [RHBridge](Applied/RHBridge.lean) sets `maxHeartbeats` to 4,000,000, with a local 2,000,000 setting, and `synthInstance.maxHeartbeats` to 200,000. The route traversals have their own budgets. Changing such a limit in a diagnostic can change resource behavior.

The 92 Tier 1 files include the frozen `Challenge` specification, 52 `HilbertPolya` files, five `Audit` files, 14 `ModularEndpoint` files and 20 `PrimeHamiltonian` files. The banded project imports modules from both `HilbertPolya` and `ModularEndpoint`. The seven `Applied` files add the arithmetic development. Only `Applied.RHBridge` imports the 26 `Development` roots directly. The frozen specification contains the open placeholder at line 77. A proof of its type appears separately in [Solution](Applied/Solution.lean#L17-L21).

## 2. Offline checks

Use Python 3.11 or later from the root of this export. No Lean installation or network access is needed.

```bash
python3 -B scripts/verify_export.py
python3 -B scripts/test_verify_export.py
```

The [checker](scripts/verify_export.py) binds the 99 Lean sources, build settings and historical receipt directories to the reviewed snapshot. It checks the import graph, each library's roots, the frozen specification hash, the four comparator lists, the [declaration map](paper_lean_map.json), archived hashes and selected log records. The tests cover substituted namespaces, changed statuses and revisions, altered compiler options, misplaced library roots and unrecorded omissions. The source scan recognizes the declarations and namespaces used here. It cannot infer types, prove that a paper statement follows from a named lemma or recheck a compiled proof.

The verifier reads 19 `SHA256SUMS` manifests and two further input lists. It verifies 198 file references in their historical directories. Seven names are absent from those directories. The expected missing sets and hashes are explicit. The [receipt index](verification/README.md) identifies the duplicate copies and the remaining limitations. Nine historical readers exit 0. The K496 and K508 progress readers return 3 because replay was incomplete.

## 3. Independent checks and archived evidence

[The v3.3.0 build workflow](https://github.com/minhtuev/hilbert-polya-lean/actions/runs/53238698728) reported success at source commit `5f0ea1c4390a131296b173ba8a6c8ff9fcd88e84` for its [offline audit](https://github.com/minhtuev/hilbert-polya-lean/actions/runs/53238698728/job/164868664847) and [92-file compiler job](https://github.com/minhtuev/hilbert-polya-lean/actions/runs/53238698728/job/164868726868) (passing all 121 CI audit assertions, including 13 direct-route/control assertions, 12 `#hp_natural` naturality scans, and 96 `#print axioms` reports with standard axioms only and zero `sorryAx`). The [v3.3.0 6-kernel comparator job](https://github.com/minhtuev/hilbert-polya-lean/actions/runs/53238700481/job/164868670445) (artifact [18442674586](https://github.com/minhtuev/hilbert-polya-lean/actions/runs/53238700481/artifacts/18442674586)) reported acceptance by all six independent checkers at the same commit across all four Tier 1 configurations. (Earlier baseline runs remain archived for v3.2.0 at [52725028129](https://github.com/minhtuev/hilbert-polya-lean/actions/runs/52725028129) and [52725030942](https://github.com/minhtuev/hilbert-polya-lean/actions/runs/52725030942), and for v3.1.0 at [52212798972](https://github.com/minhtuev/hilbert-polya-lean/actions/runs/52212798972) and [52212798936](https://github.com/minhtuev/hilbert-polya-lean/actions/runs/52212798936).)

| Configuration | Named roots |
| --- | ---: |
| [Jacobi](verification/kernels/comparator_jacobi.json) | 4 |
| [Banded equivalences](verification/kernels/comparator_banded_equiv.json) | 8 |
| [Banded assembly](verification/kernels/comparator_banded_assembly.json) | 45 |
| [Modular](verification/kernels/comparator_modular.json) | 37 |

Each configuration uses the same module for challenge and solution. The workflow checks log messages for Lean in default and paranoid modes, lean4lean, nanoda, con-leche and con-ron. It checks the **94 selected theorem roots**. Their combined local module imports contain **77 of 92** Tier 1 files. Importing a module does not check every declaration in it. The optional full-environment job is nonblocking. Neither procedure covers Tier 2. The public job record establishes its reported outcome.

| Archived build | Files | Extension and wrapper axiom reports | Other axiom reports | Source warning headers |
| --- | ---: | ---: | ---: | ---: |
| [v3.1.0](verification/v3.1.0/full_90mod_v31.log) | 83 + 7 | 53 + 74 + 12 = 139 | 28 | 164 |
| [v3.0.0](verification/v3.0.0/full_88mod_v3.log) | 81 + 7 | 43 + 61 + 9 = 113 | 28 | 164 |

The sums count modular reports, banded reports and the two corresponding applied wrappers. They include an axiom-free result. Eight reports in the other five Applied modules are outside these sums. Each log contains 152 warning headers in `Applied.RHBridge` and 12 in Tier 1. Each worker exited 0. The [90-module summary](verification/v3.1.0/full_90mod_v31_summary.json) records 84.00 GiB peak child RSS, 2,813.01 seconds and seven applied output digests. The original receipt notes are hash-bound and retain an incorrect zero-warning summary. The raw logs take precedence. The [63-file log](verification/v2.0.0/full_63mod_v2.log) records the Jacobi baseline.

The transitive [naturality scan](HilbertPolya/PrimeJacobi/Naturality.lean) looks for a specified set of fragments and nonstandard axioms. It cannot detect every possible semantic encoding. The direct compact and signed checks in the applied log report zero unresolved names, zero nonstandard axioms and zero matches for the named legacy transfer. The corresponding legacy positive controls have **32 and 67** matches. These are counts of matches in proof dependencies.

Log digests authenticate the preserved bytes relative to their manifests. The archived worker summary does not independently bind every source and the worker to the later Git tag. For a new build, keep the source commit, a file manifest, worker digest, compiler identification, exact inputs and outputs, full logs and comparator configuration with the result.

## 4. Checking the upstream input inventory

This optional step checks a compressed public index. The second command reads the attached exclusion list and Mathlib index. Neither command downloads the module archives.

```bash
set -eu
index=0289e5c3d13cebb1dc45eda64ad73571dcf94fbb5a2b5b1799bd22b8825f4d0a
curl --fail --proto '=https' --output "$index.jsonl.gz" \
  "https://rh-cache.taucetiproject.org/ci/module-manifests/$index.jsonl.gz"
python3 -B scripts/check_upstream_index.py "$index.jsonl.gz"
```

The header identifies the source tree `612386007adebbfa6651fdca9b1ab8f560ab2722`. Applying the [159 exclusions](verification/K365/excluded.json) to 149,396 module records leaves 149,237 names. Their sorted source paths have SHA-256 `770ee72dff5fa19bd0a230f403b7347b16eb580a783ed4509ca25e8c1b3defd9`. The [Mathlib index](verification/K365/math.json.gz) contains 9,117 cache entries.

For an existing cache, add `--cache DIR` to verify every file hash. Mathlib entries are pairs of file name and SHA-256. The corresponding URL is `https://cache.mathlib.org/mathlib4/f/FILE.ltar` and the cache name is `ml-FILE.ltar`. Arithmetic records give module, dependency hash, file name and SHA-256. The URL is `https://rh-cache.taucetiproject.org/artifacts/leanprover-community/riemann-hypothesis/KEY.art` for a file named `KEY.ltar`. Keep the latter name in the cache. A passing index check alone says nothing about the availability of those individual archives.

The [historical worker](verification/DirectApplied/verify.py.txt) shows the restoration format. Mathlib files unpack at the project root. Each arithmetic file uses the recorded dependency hash and two base directories, `rh/lib/lean` and `rh/ir`, each extended by the parent of the module path. Check that the corresponding `.olean` exists under `rh/lib/lean`. The historical worker expects an older proof archive. It is evidence for the format, not a standalone builder for this tree.

## 5. Reproducing the seven applied compilations

The following recipe is for a separate, adequately provisioned Linux checkout with verified arithmetic objects already staged. It assumes that the 92 Tier 1 files and matching Mathlib dependencies have already been compiled under the pinned toolchain, as in the [source workflow](.github/workflows/ci.yml). A full source build is resource intensive. Run with Bash from a fresh checkout and retain all logs.

```bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
lean --version | grep -Eq '^Lean \(version 4\.36\.0, [^,]+, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release\)$'
: "${RH_LEAN_DIR:?Set RH_LEAN_DIR to the absolute staged rh/lib/lean directory}"
test -d "$RH_LEAN_DIR/Development"
project="$PWD/.lake/build/lib/lean"
test -f "$project/Challenge.olean"
test -d "$PWD/.lake/packages/mathlib/.lake/build/lib/lean"
mkdir -p "$project/Applied" applied-logs
export LEAN_PATH="$project:$RH_LEAN_DIR"
for dependency in "$PWD"/.lake/packages/*/.lake/build/lib/lean; do
  if test -d "$dependency"; then
    export LEAN_PATH="$LEAN_PATH:$dependency"
  fi
done
for mod in RHBridge PrimeEstimateFromRH CompactApplied SignedApplied Solution \
           ModularEndpointApplied PrimeHamiltonianApplied; do
  lean -j1 -R . -DautoImplicit=false -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 --tstack=400000 \
    -o "$project/Applied/$mod.olean" "Applied/$mod.lean" \
    2>&1 | tee "applied-logs/$mod.log"
  sha256sum "$project/Applied/$mod.olean" >> applied-logs/outputs.sha256
done
```

Inspect all seven logs. Confirm that the direct checks have zero matches and the positive controls have positive counts. Check the named axiom reports, the separate compact target and the signed strip guard. A successful compilation with trusted imports and a fresh replay are different results.

## 6. Replay status

The [earlier broad replay](verification/K508/entrypoint.log) checked 597,981 of 1,491,852 declarations in a previous joint proof before exit 137 in batch 769. That transcript does not isolate a cause. The [targeted diagnostic](verification/K508T/launch.out.txt) reached ordinals 0–65 and started number 66, `GlobalTheory.segment_nu_nu`, before exit 128. Its imported boundary was trusted. Neither attempt establishes a fresh replay of the present applied closure. No conclusion about the validity of an individual theorem follows from those interrupted runs.
