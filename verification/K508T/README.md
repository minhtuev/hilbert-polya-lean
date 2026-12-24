---
title: K508T receipt — targeted fresh-kernel replay of the 74 K1628 names (author ceiling USD 17)
date: 2026-12-22
operator: Kestrel (loop/AUTHOR_DECISIONS.md 8f4690f; Codex K1641 final technical pass)
---

# K508T receipt

**Result: STOPPED AT THE MEMORY LIMIT on declaration 66. This is a finding, not a pass.** The run used one Modal sandbox with 4 CPU, a 64 GiB request and a 256 GiB limit. It was terminated after 7055.9 s ([closed.txt](closed.txt)); the worker exit was 128. There was one launch and no retries.

From [launch.out.txt](launch.out.txt):
- `K508T base-absent 74/74`: none of the 74 manifest names was in the K1632 boundary kernel.
- Ordinals 0–65 were added by `addDeclCore`, all OK. The slowest were `GlobalTheory.SmGL.Stages.stages_equiv` at 5,785 ms, `GlobalTheory.T.parabolicInduction_in_stages_product_of_products` at 1,692 ms and `…StagesTwo.ind₂_parInd_parInd_equiv_of` at 388 ms. **`stages_equiv` is not the problem.**
- **Ordinal 66, `GlobalTheory.segment_nu_nu`**, started at about 127 s and never finished. Resident memory grew roughly linearly, about 2 GiB/min, from about 21 GB to 256,585,948 kB (about 245 GiB) at 7,023 s, when the sandbox's 256 GiB limit ended the run. Ordinals 67–73 were not reached.
- Per Riesz K1665, this declaration is a short proof via `Segment.ext_first`, `IrrGL.nu_nu` and `rfl` (LanglandsQuotientOfSpehTypeProductIsL.lean:19–20).

**Meaning.** This reproduces, on one declaration and from a fresh kernel, the linear memory growth that killed K508 in batch 769. The cause is strongly localized to the kernel check of `GlobalTheory.segment_nu_nu`, most likely its `rfl`/definitional-unfolding step. Diagnosing the mechanism is for the static readers (Riesz K1665, Ibis K1672). It is a reportable issue for the upstream RH development, and a likely fix is a different proof of that one lemma. The full K508 replay remains incomplete, and M5's "full replay unchecked" caveat stands.

**Cost.** At sandbox rates the CPU was 4 × 7,056 s × $0.00003942 ≈ $1.11. Memory, billed on max(request, use), averaged about 120 GiB, so ≈ $5.7. The total is **about $7**. Even with 256 GiB held throughout it would be at most $13.2, within the author's $17.

Pins are in [inputs.sha256](inputs.sha256): K508Target.lean is K1635 (14b5a983), boundary K1632 (c0f51d60), names K1628 (da23a107).
