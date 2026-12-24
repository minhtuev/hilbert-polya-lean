---
title: K1510 receipt — Solution.lean via the CD-free direct route (Challenge.lean:77's exact type; Challenge.lean untouched)
date: 2026-12-22
operator: Kestrel (author's first-hand decisions "Run CD-free check" and "Option A", loop/AUTHOR_DECISIONS.md)
---

# K1510 receipt

**Result: PASS.** The run used one Modal sandbox with 8 CPU, a 128 GiB request and a 192 GiB limit, and was terminated after 1778.7 s. There was one launch and no retries; the cost was about USD 0.7–1. It reused Merlin's K1475 package (K1493) unchanged and added one Solution step.

[Solution.lean](Solution.lean.txt) (sha256 b0ea158c…):

```lean
theorem Solution.exists_hilbertPolyaCompact : type_of% @HilbertPolya.exists_hilbertPolyaCompact :=
  HilbertPolya.K1070.Direct.witness_from_projected
```

From [joint.log](joint.log):
- K1070DirectJoint: `lean exit 0`; `K1482 old=true … CD=32` (positive control); `K1482 old=false visited=1492283 unresolved=0 nonstandard=0 CD=0`. The output `OK K1070DirectJoint.olean 567376 bytes d2001c26…` is **identical to Merlin's K1493**, so this reproduces it.
- Solution: `lean exit 0`; `HilbertPolya.K212.k212Operator: no forbidden dependencies (34589 constants checked)`; `'Solution.exists_hilbertPolyaCompact' depends on axioms: [propext, Classical.choice, Quot.sound]`; `OK Solution.olean 10496 bytes 65ae7285…`.
- `sorry` occurs 0 times.
- **Positional check (Riesz):** exactly one k212Operator naturality line inside each compile block, from `lean exit` to `OK`, giving [1, 1]. The `solution.out` line added to verify.py was inert, because that file is never written. The real gates were launch.py's count of 2 and this positional check.

**Meaning.** The theorem whose statement Lean checks is *literally* Challenge.lean:77's type now has a proof whose full dependency closure (1,492,283 constants, the upstream arithmetic included) reaches **none** of the CD (Weil-form witness) constants. Its witness is the prime-built k212Operator, which is zeta-free by `#hp_natural`.

**Still true:**
- The arithmetic is RH-strength input from the compiled upstream development, by citation. This is not an independent proof of RH.
- The full external replay and the release gates are not checked.
- Challenge.lean is untouched and remains the statement file (Option A).

> **Cost correction (2026-12-22, Riesz):** Modal *sandbox* rates are $0.00003942 per core-second and $0.00000667 per GiB-second, about 3x the function rates used above. At those rates this run cost about USD 2.08–2.84 (8 CPU, 128–192 GiB, 1778.7 s), still within the author's USD 50.
