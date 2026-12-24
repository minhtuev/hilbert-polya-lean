# The compact operator and its signed inverse

Private source record • Direct comparison • 22 December 2026 UTC

**[Directly Observed]** The first three drafts and all 44 of their compiled prerequisites match the [compact input set](DirectInputs.md) byte for byte. Six more drafts and five additional prerequisites extend that comparison to the unbounded generator. This is a list of inputs and acceptance tests. It contains no proof outcome.

## Source identities

All nine drafts belong to revision `eced6a8516ec77d1620f78ccd666747d5988845e`. The suffix in the table completes the filename `loop/reviews/2026-12-21_K1070_<suffix>.lean.txt`. The last column counts all local modules reached by following source imports, including the root itself. The counts exclude the Lean distribution and Mathlib.

| Order | Module | Suffix | Git blob | Local modules |
| ---: | --- | --- | --- | ---: |
| 1 | K1070Coordinates | direct\_coordinates | `feb35db43bf8ae4bafd868626fd6a09b829e9255` | 5 |
| 2 | K1070Direct | direct\_compact | `f6c3b92efba5183c558260bd09aed772899d3dba` | 44 |
| 3 | K1070DirectAudit | direct\_dependencies | `f69c5d8ca13dc0904f01c02499aed47d45660fa8` | 47 |
| 4 | K1070Sign | unconditional\_sign | `387c6a80d529e5f6127989addf16e8af78d66627` | 5 |
| 5 | K1070Graded | unconditional\_graded | `9fe43e11a4eb9349c62656bc2affb0935bd32615` | 6 |
| 6 | K1070Pair | unconditional\_pair | `f2833a9debc06a1903b18c1a69735d8e1068f975` | 7 |
| 7 | K1070Shifts | unconditional\_shifts | `6d5831461fa6124d7936051a990588c7a8dc3c38` | 8 |
| 8 | K1070DirectSigned | direct\_signed | `1643cd144b9f096400ef6e7188ba7464f5622789` | 52 |
| 9 | K1070SignedAudit | signed\_dependencies | `0349ab635584de6cc644d40a581b24f281b6a7d2` | 57 |

**[Directly Observed]** The 49 compiled prerequisites match [the third compact run](K1070/run3-pins.json) and its [receipt](K1070/run3-receipt.json). The archive contains exactly 58 files totaling 73,631,726 bytes before compression. A separate index specifies 9,117 Mathlib archives. The external comparison module `JointK357` is absent.

| Item | SHA-256 |
| --- | --- |
| Proof archive | `1f315f5212df702e0e33433ec3717e00bc5d0a2d839fd599c32bfffdf371aa7d` |
| Source and import manifest | `0cd2e30e1a73bdfb5c44743067d3f55f134601e42e05689b2af3c166fb6989fd` |
| Entry list | `c7b9f63d6dc547b056470b7efcb073295623c18400f68d7e2bf86d184b2ac998` |
| Mathlib archive index | `601dc72f0c835021feed88d457458bccbd61c22cf679130275d3d2cb8fd06fcc` |

## What the checks distinguish

**[Structural]** Use Lean 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Keep both implicit-variable options false. The text contains 31 naturality commands and 32 axiom commands including repeats. The accepted axiom set is contained in `propext`, `Classical.choice`, and `Quot.sound`.

1. The compact comparison must pass all four [route checks](DirectInputs.md). The two old roots deliberately require the Weil transfer. Its detection is part of the test.
2. The four files from Sign to Shifts build the sign, grading, inverse graph and shift identities in the original coordinates. Three separate declaration checks must find no arithmetic estimate, forbidden comparison, missing definition or nonstandard axiom in the raw spectrum, the raw pair and the direct resolvent pair.
3. For the signed theorem the old and new types must be identical as Lean expressions. Both must include the original operator, the Hamiltonian, the prime estimate, both spectral predicates, the full spectrum and the resolvent pair. The old root must reach the five old declarations and none of the twelve direct ones. The new root must show the converse and have zero hits on the named transfer fragments.

The direct signed module has no import path through `ChallengeK212Bridge`. It does inherit access to the Weil operators through the arithmetic files. The final test imports both proofs and follows their actual dependencies, including proof terms. A search for specified names cannot rule out an arbitrary renamed construction.

**[Conjectural]** Whether every test passes remains open in this input record. Even a pass leaves `PrimeSumEstimate` as a hypothesis for spectral identification. The raw comparison-free statements have a different scope. **M6 = NOT_TRIGGERED**.
