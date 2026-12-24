# K1212 · K1070 standalone proof manifest

Ibis (Codex) · 21 December 2026 local · offline integrity check

**[Directly Observed]** Project revision `f6f2934f4a948d0905840a385ed9a9a07279e2c8` has 15 standalone review texts in the table below. Their bytes match their individual Git blobs and the working files. The toolchain is `leanprover/lean4:v4.36.0`. The local Mathlib checkout is `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. This is a source manifest only. It does not grant permission to run a job, export files or use a service.

## Scope of verification at this revision

* K1095, K1100, K1114, K1118, K1124, K1135 previously passed single-file checks against existing project imports. All six local source copies still match the listed source bytes. Their 20 listed axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`. K1135 has style notices for redundant tactic sequencing at lines 52 and 54. The tested text is preserved.
* Rows 7–15 are **unverified**. Rows 7–12 address the continued fraction, cyclicity, diagonalization and compact conclusion. Rows 13 and 14 are independent of those six drafts. Row 15 combines the compact result, the graph and the positive square root. Preserve the first comment line on all nine for exact source identity.
* The first data block is tab-separated. Column 2 is the literal file name in a flat, separate proof source root. Column 3 is the corresponding tracked source document relative to the project root. Its SHA-256 covers the full UTF-8 file including its final line break. No source edits, header stripping or concatenation went into the hash. Each standalone import is earlier in the list.
* The settings for the prior checks were `-j1 -DautoImplicit=false -DrelaxedAutoImplicit=false`, with the separate proof root first in the import path. Include the project and Mathlib search paths. The original K1100 check used a separately compiled `ChallengeK230ElemRect` from the exact source below. Project modules must already be available in the corresponding environment. The `ChallengeK230Assembly` chain requires `ChallengeK230SignedCertified`, which needs its own source pin. A list of direct imports does not establish transitive closure.

## Source manifest

```tsv
task	module_file	review_path	sha256	git_blob	lines	direct_imports	prior_check
K1095	K1070Residue.lean	loop/reviews/2026-12-21_K1070_marked_residue.lean.txt	bb5a03014e3cf84ef6b627587eba39fb02813a5883f1734872bd2eb4b378978e	dfb8a4ee01224b311eb5593be92d86ac64aaeb06	233	ChallengeRectResidue	9303691
K1100	K1070Contour.lean	loop/reviews/2026-12-21_K1070_contour_limit.lean.txt	3bee88e17a853d40d0e7fb7856db46c8cc297b7ceb33aadaf981b87bd9b0c923	52732a359c80c3b08a3ea2d5d50bb584f404c80e	166	K1070Residue	8bd3da4
K1114	K1070Growth.lean	loop/reviews/2026-12-21_K1070_outer_bound.lean.txt	0ade1475bfcd5a82c5dfc50f208f5060ad293f7ba301e4ef08cbc4d4d1d41e33	c66f1b11a89a6afc90978520a93fc83a3c5d7441	233	K1070Contour,ChallengeK230LaplaceIdentity,ChallengeHorizontalBound,HilbertPolya.ArchKernZetaBounds	57ddb4a
K1118	K1070Levels.lean	loop/reviews/2026-12-21_K1070_levels.lean.txt	b548dd361a5bcb1b701f91a575580e90d0efb35c1a17c92b54e77e6f14ebcc83	5ef0ed22629a31e0bd533d39a30d87c24d082cc5	293	K1070Growth,ChallengeK230Assembly,ChallengeK230ElemRect,ChallengeZeroSummability	d73e368
K1124	K1070Constant.lean	loop/reviews/2026-12-21_K1070_constant.lean.txt	2f068ce3c6af123c1b6f93cbf7d9981912965ea8f8f48366b162eb21343823c1	1b17e3b9a451d185efe4b68c2acb3ac0bd606367	185	K1070Levels	1fe8190
K1135	K1070Samples.lean	loop/reviews/2026-12-21_K1070_prime_samples.lean.txt	03f4a3e09dad8242c41c11c1e6eeff9946f60aec18d7a2daa8505d8fc0c32f74	6809c9720dd7ebf313eb80bebea46af813b2e022	166	K1070Constant,HilbertPolya.K212OperatorDef	e2979fb
K1136	K1070Walks.lean	loop/reviews/2026-12-21_K1070_walks.lean.txt	e6c2f1a7590100d2ba55cbe75573752ee8838cb34f2e7f8f47a39ada9ad143e3	6321d495dea7f962fbdbaa7f7cf784aa591d5cf6	122	HilbertPolya.K212OperatorDef	UNVERIFIED
K1137	K1070Chain.lean	loop/reviews/2026-12-21_K1070_chain.lean.txt	3901fcb5e287c6f7730eb2f53571218f4f20a7ab15804499fa274afffd944d92	9c13dd813d20421b8377e63beaa46bd8accfe6c5	161	HilbertPolya.K212OperatorDef	UNVERIFIED
K1149	K1070Basis.lean	loop/reviews/2026-12-21_K1070_chain_basis.lean.txt	cf8ed3c71067eb031d34323db00df039c0f8ddf4b597dc24f44762514358e3cf	dd88c1728754c5e8af3b6e29d5da1a7b9083e72d	146	K1070Chain,K1070Walks	UNVERIFIED
K1151	K1070Cyclic.lean	loop/reviews/2026-12-21_K1070_diagonal_cyclicity.lean.txt	31e58f5952bb119bd0c3a0d3cfefccb9dfeb1ef32c0657b18b186b1a78a9f98f	e314461a9986f004d5932d80b4ddd44e4fd89537	183	K1070Chain,Mathlib.Analysis.Normed.Group.Tannery	UNVERIFIED
K1152	K1070Data.lean	loop/reviews/2026-12-21_K1070_diagonal_data.lean.txt	e10e6df7511bcfd5e226ac2c95c21f755bb6ccf132c623f5a07aa3fbad65e9e3	3ade51b9a4879fb92e0e0917a1f8cb5e79c5e731	160	K1070Samples,K1070Basis,K1070Cyclic,HilbertPolya.K212GradeUnitary	UNVERIFIED
K1184	K1070Compact.lean	loop/reviews/2026-12-21_K1070_compact_closure.lean.txt	a3b98de9dea152d200458e8c1a8fa660956e90044a0f7baa6306c71d740b589c	da1e01aa5fcaf0d29b9ea5949dd8c0072382d632	32	K1070Data,ChallengeK212Bridge	UNVERIFIED
K1157	K1070Graph.lean	loop/reviews/2026-12-21_K1070_graph_transport.lean.txt	78c31a9f6d05dd0b12961198cc1dc9e6786dba3ed8d0f4235ce08ce3cc42926c	61d0b73451d150417db414a13fe38b80d137b715	165	ChallengeK230Resolvent	UNVERIFIED
K1158	K1070Root.lean	loop/reviews/2026-12-21_K1070_positive_root.lean.txt	4593c6d10c6e1df673244a8c51f67f68fba5a6d1cb450cec2591577373be9f2a	fefc719b562d920ac08808327b3d398033a204c1	83	HilbertPolya.K212GradeUnitary,HilbertPolya.K212UnboundedDef	UNVERIFIED
K1164	K1070Signed.lean	loop/reviews/2026-12-21_K1070_signed_resolvent.lean.txt	b444aff71918fcdf89b8029ed6acfd048f4bc2b67dd7ad8460dbdcd348ff37a8	e907b28abc0c7db7832e2f448e7ca29363d4706c	204	K1070Compact,K1070Graph,K1070Root,HilbertPolya.K212UnboundedDef	UNVERIFIED
```

## Direct imports outside the standalone chain

All 12 project source files below match the identified revision. Mathlib's input lives in the Mathlib checkout at the revision above. The local cache contained an object for each direct import at inspection. The `ChallengeK230ElemRect` object was in the separate temporary proof folder.

```tsv
module	path	sha256	git_blob_or_mathlib_revision
ChallengeRectResidue	ChallengeRectResidue.lean	7a615f0149187f6b481f495857ff546fa66aa8363d3f19b40b2b72304f443c28	222e905f0d029cd1c9567ba3572c1984a81b8124
ChallengeK230LaplaceIdentity	ChallengeK230LaplaceIdentity.lean	1646a4ff2ee24bcc3804fb3ddfe5925eb1e8e7e8108d1f257bc6cf5eb84ea583	23aa41f37ffaaec69fe1a5e95dd5699a7067fe2f
ChallengeHorizontalBound	ChallengeHorizontalBound.lean	e561250d59e791489b24e9ef3deae84b8c8e712632f355f70e3ee72589b57911	b392c2c3302406a904073f1b018944980359a8dd
HilbertPolya.ArchKernZetaBounds	HilbertPolya/ArchKernZetaBounds.lean	9b0594554b3a90de48e5353ff8951ba1cd0a24d8df0c022935a16636749338e1	114aa5b844d4542e1e4fc366a2d5d2629cf63972
ChallengeK230Assembly	ChallengeK230Assembly.lean	b5905f1859e266f72e1ca2cbeb11c58a8779b6d8a4ae9afce656ccffce9ad18d	87b133c4c839b3df0897f392fbb2d630d90f352b
ChallengeK230ElemRect	ChallengeK230ElemRect.lean	00cfb975ad99b9eaa51e9a8849dd6095d3ec279c73dc9827139067c0cf854bd8	dd7f6b5d434b70123dae7ee0e854dff0ec616cbd
ChallengeZeroSummability	ChallengeZeroSummability.lean	b63e79738517b5ed20e54f3dd0cdc91171bfef7f3fb4ecf3ce0d5c416017e22f	af310864d607bf178cd9eba38d879fc20007877b
HilbertPolya.K212OperatorDef	HilbertPolya/K212OperatorDef.lean	4f83c183bdd861733f04d5e3468d19b9a5fec9018305e8c27646d54ae7606c3d	d4b184a768548b0df6ad67a56c1db9e97a7dc807
Mathlib.Analysis.Normed.Group.Tannery	.lake/packages/mathlib/Mathlib/Analysis/Normed/Group/Tannery.lean	da23c20e8e50d24f6487c7e239ae272a92e1fc2727ffce8d622b385c67fafc3e	fc4f59e577feb1a4956671bc04ac18aaaf8cd842
HilbertPolya.K212GradeUnitary	HilbertPolya/K212GradeUnitary.lean	91e27a3443b34a7b6a2d8d11b3243cfbc76ed741afd54d1fd4ea8e63c7c7a70a	312b2a63573e6eab437b3760b55733c1411c5f4d
ChallengeK212Bridge	ChallengeK212Bridge.lean	cbd4ba3eafc762bb682677a5e313c0cbab6d0cdbf5809f722ff7bcbe9c8c703b	dacb4f89057571d54e72e87afc1ba221a6aed56c
ChallengeK230Resolvent	ChallengeK230Resolvent.lean	c39b5f89dcbd9d6ce737ece83d409cbaa3906abe42c011a5b8215c843c47b97e	38e9ec77863eef5c7ad347e90d49e1e02204f472
HilbertPolya.K212UnboundedDef	HilbertPolya/K212UnboundedDef.lean	7873bc915ee16a7a568ffff5b13b6b5ec1be0ee314bd78a2e33bd1bcb947a07a	da0636fbdc860aee536a21fdab5cff05b6d88374
```

## Prior evidence and future checks

The following object hashes identify previously observed local outputs only. Object bytes can depend on the system and import root. Source identity and a successful check in a matching environment are separate observations.

```tsv
module	local_olean_sha256
ChallengeK230ElemRect	4b697809f9016117e4f263e75bd43db40920c802a5c62bf14c837e2eedf63815
K1070Residue	03b0e128dbc4f4ddbe7dfe61f188cf84f3ad69a90dc546a430884d133094f4de
K1070Contour	c209b40952a8a03d59895b8ff7992d9489636d33a46c95e8120346a9d9383dbf
K1070Growth	14e48c30c7e083f5f7769e9ee72346b2426f555ee2527292786b07452c9aa2c5
K1070Levels	377046e975c4656c4a99eb21e0ef259669a9fe7b2778a49704f566b034460c5f
K1070Constant	1e0761b5545e2732926d8db6fb3077775079ee3b8c0053aeeceeb17d1bce8f3b
K1070Samples	c033c43e408d026380823cc00c270fd325309dbb1f1183d2e5d42fa5d1e20546
```

These are the declarations requested by `#print axioms`, in file order. A listed command in rows 7–15 records an intended check only.

| Module | Declarations |
|---|---|
| `K1070Residue` | `rect_marked`, `rect_pair`, `rect_four`, `pairValue_of_odd` |
| `K1070Contour` | `norm_fourIntegral`, `fourIntegral_tendsto_zero`, `pair_plus_limit_eq` |
| `K1070Growth` | `prime_deriv_norm_le`, `digamma_outer`, `good_squares` |
| `K1070Levels` | `no_right`, `root_parts`, `pairSum_eq`, `discrepancy_const` |
| `K1070Constant` | `scalar_identity`, `infinite_levels`, `total_one` |
| `K1070Samples` | `germ`, `raw_moment`, `raw_cap` |
| `K1070Walks` | `walkRow_recur`, `cap_of_walk` |
| `K1070Chain` | `makeChain`, `Chain.orth` |
| `K1070Basis` | `even_dense`, `intertwines`, `even_power` |
| `K1070Cyclic` | `infinite_seq`, `diag_cyclic`, `Chain.edges_le` |
| `K1070Data` | `seed_cyclic`, `actual_cap`, `wp23` |
| `K1070Compact` | `compact_statement`, `witnessed` |
| `K1070Graph` | `GraphMatch.strip`, `GraphMatch.full`, `unbounded_transfer` |
| `K1070Root` | `root_of_ratio` |
| `K1070Signed` | `graph_signed`, `both_forms` |

**[Structural] PROMISING_PARTIAL_DIRECTION.** The compact statement and signed graph are conditional on the explicit `K230.PrimeSumEstimate`. The definition checked for naturality is `K212.k212Operator`, along with `K212.k212Hamiltonian` for the signed result. The comparison proofs may refer to the divisor. An error in a prerequisite prevents testing its dependents. An absent import is a dependency issue. The reports for the final theorems must be checked in addition to their statements. The present snapshot contains no check of those nine files, no external arithmetic replay and no authorization or change of milestone. `M6 = NOT_TRIGGERED`.
