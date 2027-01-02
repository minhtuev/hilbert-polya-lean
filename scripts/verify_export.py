#!/usr/bin/env python3
"""Zero-dependency offline verification suite for hilbert-polya-lean (99-module layout).

Requires Python 3.11 or later. Checks the frozen source and evidence inventory,
comment-stripped syntax, local import graph and per-library roots, qualified
references, comparator configuration, archived logs and reader outcomes.
The seven known omitted artifacts are identified explicitly. Nothing here runs
Lean, verifies mathematical types or performs a fresh kernel replay.
"""

from __future__ import annotations

import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
VERIF = ROOT / "verification"

CHALLENGE_SHA256 = "17bf22934909c28bc61d56d826bd1e0f7d6b760b50e5ab295daa366fa1d6730b"

EXPECTED_MODULES: set[str] = {
    "Challenge",
    # HilbertPolya (52 modules)
    "HilbertPolya.PrimeJacobi.Naturality",
    "HilbertPolya.PrimeJacobi.CompactOperator",
    "HilbertPolya.PrimeJacobi.Hamiltonian",
    "HilbertPolya.PrimeJacobi.GradeUnitary",
    "HilbertPolya.PrimeEstimate.PrimeRamp",
    "HilbertPolya.PrimeEstimate.ThetaKernel",
    "HilbertPolya.PrimeEstimate.ThetaODE",
    "HilbertPolya.PrimeEstimate.ThetaPositive",
    "HilbertPolya.PrimeEstimate.ThetaTransform",
    "HilbertPolya.PrimeEstimate.LaplaceIdentity",
    "HilbertPolya.PrimeEstimate.ElemRect",
    "HilbertPolya.PrimeEstimate.CrossingIdentity",
    "HilbertPolya.PrimeEstimate.Commutator",
    "HilbertPolya.PrimeEstimate.Resolvent",
    "HilbertPolya.PrimeEstimate.SignedCertified",
    "HilbertPolya.PrimeEstimate.Assembly",
    "HilbertPolya.Analytic.ZeroSummability",
    "HilbertPolya.Analytic.HorizontalBound",
    "HilbertPolya.Analytic.RectResidue",
    "HilbertPolya.Analytic.WeilTestTransform",
    "HilbertPolya.Analytic.WeilExplicitFormula",
    "HilbertPolya.Analytic.WeilPositivityEquiv",
    "HilbertPolya.Analytic.TierABridge",
    "HilbertPolya.Analytic.WeilForm",
    "HilbertPolya.Analytic.ArchimedeanPositivity",
    "HilbertPolya.Analytic.ArchKernZetaBounds",
    "HilbertPolya.Analytic.FiniteLPositivity",
    "HilbertPolya.Analytic.PrimeEngagingPositivity",
    "HilbertPolya.Analytic.FormResolvent",
    "HilbertPolya.Analytic.SchurCertificate",
    "HilbertPolya.Analytic.WeilGNSOperator",
    "HilbertPolya.Analytic.WeilUnboundedOperator",
    "HilbertPolya.DirectSpectrum.Levels",
    "HilbertPolya.DirectSpectrum.Growth",
    "HilbertPolya.DirectSpectrum.Contour",
    "HilbertPolya.DirectSpectrum.Residue",
    "HilbertPolya.DirectSpectrum.Constant",
    "HilbertPolya.DirectSpectrum.Samples",
    "HilbertPolya.DirectSpectrum.Root",
    "HilbertPolya.DirectSpectrum.Walks",
    "HilbertPolya.DirectSpectrum.Chain",
    "HilbertPolya.DirectSpectrum.Cyclic",
    "HilbertPolya.DirectSpectrum.Basis",
    "HilbertPolya.DirectSpectrum.Graph",
    "HilbertPolya.DirectSpectrum.Data",
    "HilbertPolya.DirectSpectrum.Coordinates",
    "HilbertPolya.DirectSpectrum.CompactTheorem",
    "HilbertPolya.DirectSpectrum.Sign",
    "HilbertPolya.DirectSpectrum.Graded",
    "HilbertPolya.DirectSpectrum.Pair",
    "HilbertPolya.DirectSpectrum.Shifts",
    "HilbertPolya.DirectSpectrum.SignedTheorem",
    # Audit (5 modules)
    "Audit.LegacyBridge",
    "Audit.LegacyCompactControl",
    "Audit.LegacySignedControl",
    "Audit.CompactAudit",
    "Audit.SignedAudit",
    # Applied (7 modules)
    "Applied.RHBridge",
    "Applied.PrimeEstimateFromRH",
    "Applied.CompactApplied",
    "Applied.SignedApplied",
    "Applied.Solution",
    "Applied.ModularEndpointApplied",
    "Applied.PrimeHamiltonianApplied",
    # ModularEndpoint (14 modules, Mathlib only)
    "ModularEndpoint.Sylvester",
    "ModularEndpoint.ObliqueProjection",
    "ModularEndpoint.EssentialWall",
    "ModularEndpoint.SpectralEndpoint",
    "ModularEndpoint.PolarTransport",
    "ModularEndpoint.BlockDecoupling",
    "ModularEndpoint.PolarInterpolation",
    "ModularEndpoint.DuhamelConvergence",
    "ModularEndpoint.DyadicPathAssembly",
    "ModularEndpoint.ModelSpaceBridge",
    "ModularEndpoint.ZetaScatteringInner",
    "ModularEndpoint.ScatteringInnerProperties",
    "ModularEndpoint.HardyModelSpace",
    "ModularEndpoint.UnboundedNormalEndpoint",
    # PrimeHamiltonian (20 modules, Mathlib + HilbertPolya bridge)
    "PrimeHamiltonian.RotationStencil",
    "PrimeHamiltonian.PowersStormer",
    "PrimeHamiltonian.NewtonPeeling",
    "PrimeHamiltonian.FiniteGroupReduction",
    "PrimeHamiltonian.JacksonSeparation",
    "PrimeHamiltonian.SiteConfinement",
    "PrimeHamiltonian.TauberianSmoothing",
    "PrimeHamiltonian.WaveTraceBridge",
    "PrimeHamiltonian.FiniteProgram",
    "PrimeHamiltonian.LimitOperator",
    "PrimeHamiltonian.WaveTraceConverse",
    "PrimeHamiltonian.BandedAssembly",
    "PrimeHamiltonian.SpectralEquivalences",
    "PrimeHamiltonian.ConcreteBandedOperator",
    "PrimeHamiltonian.BrickworkUnitary",
    "PrimeHamiltonian.PrimeBandedNatural",
    "PrimeHamiltonian.UnboundedChiralHamiltonian",
    "PrimeHamiltonian.DynamicalConfinement",
    "PrimeHamiltonian.BandedPrimeRealization",
    "PrimeHamiltonian.PrimeBandedSpectrum",
}


def sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 16), b""):
            h.update(chunk)
    return h.hexdigest()


def require(cond: bool, msg: str) -> None:
    if not cond:
        print(f"FAIL: {msg}", file=sys.stderr)
        sys.exit(1)


def strip_lean_comments(text: str) -> str:
    """Strip `--` and nested `/- ... -/` comments while skipping double-quoted string literals."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_str = False
    while i < n:
        if depth == 0 and in_str:
            ch = text[i]
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(text[i + 1])
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
        elif depth == 0 and text[i] == '"':
            in_str = True
            out.append('"')
            i += 1
        elif depth == 0 and text[i : i + 2] == "--":
            while i < n and text[i] != "\n":
                i += 1
        elif text[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and text[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(text[i])
            i += 1
        else:
            if text[i] == "\n":
                out.append("\n")
            i += 1
    require(depth == 0, f"Unclosed Lean block comment (depth={depth})")
    return "".join(out)


# Bind this offline review to the source, archived manifests and configuration
# of the specified tag. These checks detect drift. They cannot authenticate
# the historical build environment or check the mathematical scope of proofs.
SOURCE_COMMIT = "741e7e68b8fe5253da3b7e536ba73edc261a37e2"
SOURCE_PIN = "7381e64aed77d66d22801cedbff8679f0b844b2b099667bc6d79bcaae653f546"
EVIDENCE_PIN = "b09e545d3bdee174abf16a86f7e24016059fe92dc2d56f08a7faa3ecea858df1"
REFERENCE_PIN = "7d8ea8ab31a6916f44b54dbf605654bbe286db0727160cbc63b3858e94813360"
MATHLIB_REV = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
UPSTREAM_REV = "c592e91eb8f41bfd149227c09460fae0c17bf3c5"
TOOLCHAIN = "leanprover/lean4:v4.36.0"
ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
COMPARATORS = {"modular": 37, "banded_assembly": 45, "banded_equiv": 8, "jacobi": 4}
# The seven listed inputs were not distributed. Both the file names and the
# recorded hashes are pinned, including the two manifests in EVIDENCE_PIN.
OMITTED = {
    "K1510": {
        "Solution.olean.bin": "65ae7285a5cc1efd541c4cb563cf071f7eb7c32019399e521102bad5d84d0b7f",
        "K1070DirectJoint.lean": "fef35ab004d97f9371abbec26e8b120c497d3cf4975a0fe4fdf741f4fb2abb46",
        "proof-only.zip": "55a0131883f20e66e553ca9ae8b84d19fc545a90288a1615f95dc554f77f9f7f",
        "objects.json": "6f7ae10e58ce2daef2668819cd38fa29cf150851ff5d07b4d5ab3882050c8a48"
    },
    "K508T": {
        "K508Target.lean": "14b5a9835e070881bacd360e3ce6bdcf62c128bcf19cc00fe75ecfd9f585e090",
        "boundary.json": "c0f51d6072a17bff91d665ee866174a2e97164e11930a4dc82fff41d92475547",
        "names.jsonl": "da23a1070c8bba42751fd97f598f615e0fc919d2b0e3978fa967c895c5afa323"
    }
}


def snapshot_pin(paths: list[Path]) -> str:
    data = "".join(f"{sha256(f)}  {f.relative_to(ROOT).as_posix()}\n" for f in sorted(paths))
    return hashlib.sha256(data.encode()).hexdigest()


def archived_pins(folder: Path, manifest: Path, omissions: dict[str, str]) -> int:
    seen: set[str] = set()
    missing: dict[str, str] = {}
    for line in manifest.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        digest, name = line.strip().split(None, 1)
        require(re.fullmatch("[0-9a-f]{64}", digest) is not None, f"Malformed SHA-256 in {manifest}")
        require(name not in seen and name == Path(name).name and name not in (".", ".."),
                f"Bad or duplicate path {name!r} in {manifest}")
        seen.add(name)
        target = folder / name
        if not target.is_file() and omissions:
            target = folder / (name + ".txt")
        if not target.is_file():
            missing[name] = digest
            continue
        require(not target.is_symlink() and target.resolve().parent == folder.resolve(), f"Invalid receipt {target}")
        require(sha256(target) == digest, f"SHA-256 mismatch for {folder.name}/{name}")
    require(missing == omissions, f"Unexpected omission set in {manifest}: {sorted(missing)}")
    return len(seen) - len(missing)


def check_comparators(graph: dict[str, set[str]], members: dict[str, set[str]]) -> None:
    names: set[str] = set()
    union: set[str] = set()
    configs = VERIF / "kernels"
    require({p.stem for p in configs.glob("*.json")} == {"comparator_" + n for n in COMPARATORS},
            "Comparator configuration roster changed")
    for key, count in COMPARATORS.items():
        conf = json.loads((configs / f"comparator_{key}.json").read_text(encoding="utf-8"))
        mod, thms = conf["solution_module"], conf["theorem_names"]
        require(mod in graph and mod == conf["challenge_module"], f"Unexpected comparator pairing in {key}")
        require(len(conf["permitted_axioms"]) == 3 and set(conf["permitted_axioms"]) == ALLOWED_AXIOMS,
                f"Unexpected comparator axioms in {key}")
        require(len(thms) == count and len(set(thms)) == count, f"Bad comparator name count in {key}")
        reached: set[str] = set()
        todo = [mod]
        while todo:
            at = todo.pop()
            if at not in reached:
                reached.add(at)
                todo.extend(graph[at])
        require(not any(m.startswith("Applied.") for m in reached), f"Tier 2 import in {key}")
        for t in thms:
            require(sum(t in members[m] for m in reached) == 1, f"Comparator declaration absent/ambiguous: {t}")
            require(t not in names, f"Duplicate comparator theorem: {t}")
            names.add(t)
        union.update(reached)
    require(len(names) == 94 and len(union) >= 77, f"Comparator lists or local module imports changed: {len(names)} roots, {len(union)} modules")
    print(f"      Comparator inventory only: {len(names)} roots, 4 configurations, {len(union)} local modules in the import union.")


def check_paper_map(pmap: dict, members: dict[str, set[str]]) -> None:
    expected = {
        "schema_version": 1, "version": "3.3.0", "source_commit": SOURCE_COMMIT,
        "repository": "https://github.com/minhtuev/hilbert-polya-lean",
        "lean_toolchain": TOOLCHAIN, "mathlib_rev": MATHLIB_REV,
        "upstream_rh_rev": UPSTREAM_REV, "concept_doi": "10.5281/zenodo.25677018",
    }
    for key, expected_value in expected.items():
        require(pmap.get(key) == expected_value, f"Unexpected {key} in paper_lean_map.json")
    require(len(pmap["permitted_axioms"]) == 3 and set(pmap["permitted_axioms"]) == ALLOWED_AXIOMS,
            "Unexpected permitted axioms in paper map")
    statuses = {"proved", "conditional", "applied", "partial-kernel", "paper-only"}
    require(len(pmap["statuses"]) == len(statuses) and set(pmap["statuses"]) == statuses, "Unexpected paper map statuses")
    ids = {"PrimeJacobi": "2612.07052v1", "PrimeHamiltonian": "2612.07477v1", "ModularEndpoint": "2612.07064v2"}
    require({k: v["hexagon_id"] for k, v in pmap["papers"].items()} == ids, "Unexpected paper IDs")
    entries = pmap["entries"]
    require(len(entries) == 26, "Unexpected number of paper map entries")
    for i, row in enumerate(entries):
        title = f"paper map entry {i}"
        require(row["paper"] in ids and row["status"] in statuses, f"Bad paper or status in {title}")
        require(row["item"].strip() and row["scope_note"].strip(), f"Missing scope in {title}")
        mods, decls = row["lean_modules"], row["lean_declarations"]
        if row["status"] == "paper-only":
            require(mods == [] and decls == [], f"Paper-only entry lists declarations in {title}")
            continue
        require(mods and set(mods) <= members.keys() and len(set(mods)) == len(mods), f"Bad modules in {title}")
        require(decls and len(decls) == len(set(decls)), f"Missing or duplicate declaration in {title}")
        require(all(m.startswith("Applied.") == (row["status"] == "applied") for m in mods),
                f"Wrong Applied status in {title}")
        for name in decls:
            require("." in name and sum(name in members[m] for m in mods) == 1,
                    f"Missing or ambiguous qualified declaration {name} in {title}")
    # Keep editorial wording editable while binding declaration references to
    # the reviewed paper, verification status, and set of modules in each row.
    refs = [[e[k] for k in ("paper", "status", "lean_modules", "lean_declarations")] for e in entries]
    require(hashlib.sha256(json.dumps(refs).encode()).hexdigest() == REFERENCE_PIN, "Reviewed references changed")


def declared_names(code: str) -> set[str]:
    """Index the namespace/section and declaration forms used by this snapshot.

    Input has comments removed. This lexical index does not elaborate syntax or
    infer the type of a declaration. The separate source pins bound its scope.
    """
    stack: list[tuple[str, str]] = []
    names: set[str] = set()
    commands = re.compile(r"(?:noncomputable\s+)?(section|namespace|end)(?:\s+(\S+))?\s*$")
    declaration = re.compile(
        r"(?:@\[[^\]]*\]\s*)*(?:(?:private|noncomputable|protected|public|unsafe|partial)\s+)*"
        r"(?:theorem|lemma|def|abbrev|structure|inductive)\s+([\w'.]+)"
    )
    code = re.sub(r'"(?:\\.|[^"\\])*"', '""', code)
    for raw in code.splitlines():
        line = raw.strip()
        if cmd := commands.fullmatch(line):
            op, scope = cmd.groups()
            if op == "end":
                require(bool(stack), f"Unmatched end in Lean declaration scan: {line}")
                _, expected = stack.pop()
                require(not scope or scope == expected, f"Unexpected scope end: {line} (expected {expected})")
            else:
                stack.append((op, scope or ""))
        elif found := declaration.match(line):
            prefix = [name for kind, name in stack if kind == "namespace"]
            name = found.group(1)
            if name.startswith("_root_."):
                names.add(name.removeprefix("_root_."))
            else:
                names.add(".".join([*prefix, name]))
    return names


def check_library_layout(lf: dict) -> None:
    expected_libs = {m.split(".")[0] for m in EXPECTED_MODULES}
    libs = lf["lean_lib"]
    require(len(libs) == len(expected_libs) and {e["name"] for e in libs} == expected_libs,
            "Lake library roster mismatch")
    for lib in libs:
        name = lib["name"]
        roots = [n for n in EXPECTED_MODULES if n.split(".")[0] == name]
        require(sorted(lib["roots"]) == sorted(roots), f"Bad roots for {name}")
    require(lf["defaultTargets"] == ["HilbertPolya", "Audit", "ModularEndpoint", "PrimeHamiltonian"],
            "Default targets changed")
    require(all(lf["leanOptions"].get(opt) is False for opt in ("autoImplicit", "relaxedAutoImplicit")),
            "Lean implicit options changed")
    require([p["rev"] for p in lf["require"] if p["name"] == "mathlib"] == [MATHLIB_REV], "Lake revision mismatch")


def check_sources() -> dict[str, Path]:
    found: dict[str, Path] = {}
    for p in sorted(ROOT.rglob("*.lean")):
        if ".git" in p.parts or ".lake" in p.parts or "verification" in p.parts:
            continue
        rel = p.relative_to(ROOT)
        mod = ".".join(rel.with_suffix("").parts)
        found[mod] = p

    require(
        set(found) == EXPECTED_MODULES,
        f"Module mismatch: missing={sorted(EXPECTED_MODULES - set(found))}, extra={sorted(set(found) - EXPECTED_MODULES)}",
    )

    leftover_re = re.compile(
        r"(?:\b(?:[Kk]\d{3,4}[A-Za-z]?|WP\d+|wp\d+|OperatorTransfer|Ibis|ibis|Wren|Kestrel|Merlin|Claude|JointK\d+|Jointapplied|UNVERIFIED|O3b)\w*\b|DirectSpectrum §|PrimeEstimate §|signed convolution §|Milestone M-)"
    )
    for mod, p in sorted(found.items()):
        txt = p.read_text(encoding="utf-8")
        strip_lean_comments(txt)
        if mod != "Challenge":
            hits = leftover_re.findall(txt)
            require(not hits, f"Internal identifier/ticket leak in {p.relative_to(ROOT)}: {sorted(set(hits))[:8]}")

    print(
        f"[1/6] PASS: All {len(found)} Lean modules (1 Challenge + 52 HilbertPolya + 5 Audit + 7 Applied + 14 ModularEndpoint + 20 PrimeHamiltonian) verified with no extra source modules or matched internal identifiers outside the specification."
    )
    return found


def check_closures_and_lakefile(source_map: dict[str, Path]) -> None:
    imp_re = re.compile(r"^\s*(?:public\s+)?import\s+([A-Za-z0-9_.]+)", re.M)
    local_graph: dict[str, set[str]] = {}
    ext_imports: dict[str, set[str]] = {}

    for mod, p in source_map.items():
        txt = p.read_text(encoding="utf-8")
        code = strip_lean_comments(txt)
        seen_docstring = False
        for idx, line in enumerate(txt.splitlines(), 1):
            s = line.strip()
            if s.startswith("/-!"):
                seen_docstring = True
            elif re.match(r"^(?:public\s+)?import\s+", s):
                # Only reject if this import line is actual code (present in stripped code line)
                code_line = code.splitlines()[idx - 1].strip() if idx - 1 < len(code.splitlines()) else ""
                if re.match(r"^(?:public\s+)?import\s+", code_line):
                    require(not seen_docstring, f"{p.relative_to(ROOT)}:{idx}: import appears after module docstring `/-!`")

        deps = set(imp_re.findall(code))
        loc: set[str] = set()
        ext: set[str] = set()
        for d in deps:
            if d in source_map:
                loc.add(d)
            elif d.startswith(("Mathlib", "Lean", "Std", "Init", "Development.")):
                ext.add(d)
            else:
                require(False, f"Unresolved import `{d}` in {p.relative_to(ROOT)}")

        if mod.startswith(("HilbertPolya.", "ModularEndpoint.", "PrimeHamiltonian.")):
            bad = [d for d in loc | ext if d.startswith(("Audit.", "Applied.", "Development."))]
            require(not bad, f"Layer violation in {mod}: {bad}")
        if mod.startswith("Audit."):
            bad = [d for d in loc | ext if d.startswith(("Applied.", "Development."))]
            require(not bad, f"Layer violation in {mod}: {bad}")
        local_graph[mod] = loc
        ext_imports[mod] = ext

    # Verify strict acyclicity
    color: dict[str, int] = {}

    def dfs(u: str) -> None:
        color[u] = 1
        for v in local_graph[u]:
            require(color.get(v, 0) != 1, f"Import cycle detected: {u} -> {v}")
            if color.get(v, 0) == 0:
                dfs(v)
        color[u] = 2

    for m in local_graph:
        if color.get(m, 0) == 0:
            dfs(m)

    def closure(roots: list[str]) -> tuple[set[str], set[str]]:
        seen: set[str] = set()
        dev: set[str] = set()
        stack = list(roots)
        while stack:
            m = stack.pop()
            if m in seen:
                continue
            seen.add(m)
            for d in ext_imports[m]:
                if d.startswith("Development."):
                    dev.add(d)
            for d in local_graph[m]:
                if d not in seen:
                    stack.append(d)
        return seen, dev

    cond_loc, cond_dev = closure(["Audit.CompactAudit", "Audit.SignedAudit"])
    require(len(cond_loc) == 58 and not cond_dev, f"Conditional closure mismatch: {len(cond_loc)} local, {len(cond_dev)} dev")
    ext_loc, ext_dev = closure([
        "ModularEndpoint.Sylvester",
        "ModularEndpoint.ObliqueProjection",
        "ModularEndpoint.SpectralEndpoint",
        "ModularEndpoint.PolarTransport",
        "ModularEndpoint.BlockDecoupling",
        "ModularEndpoint.PolarInterpolation",
        "ModularEndpoint.DuhamelConvergence",
        "ModularEndpoint.DyadicPathAssembly",
        "ModularEndpoint.ModelSpaceBridge",
        "ModularEndpoint.ZetaScatteringInner",
        "ModularEndpoint.ScatteringInnerProperties",
        "ModularEndpoint.HardyModelSpace",
        "ModularEndpoint.UnboundedNormalEndpoint",
        "PrimeHamiltonian.RotationStencil",
        "PrimeHamiltonian.PowersStormer",
        "PrimeHamiltonian.NewtonPeeling",
        "PrimeHamiltonian.FiniteGroupReduction",
        "PrimeHamiltonian.JacksonSeparation",
        "PrimeHamiltonian.SiteConfinement",
        "PrimeHamiltonian.TauberianSmoothing",
        "PrimeHamiltonian.WaveTraceBridge",
        "PrimeHamiltonian.FiniteProgram",
        "PrimeHamiltonian.LimitOperator",
        "PrimeHamiltonian.WaveTraceConverse",
        "PrimeHamiltonian.BandedAssembly",
        "PrimeHamiltonian.SpectralEquivalences",
        "PrimeHamiltonian.ConcreteBandedOperator",
        "PrimeHamiltonian.BrickworkUnitary",
        "PrimeHamiltonian.PrimeBandedNatural",
        "PrimeHamiltonian.UnboundedChiralHamiltonian",
        "PrimeHamiltonian.DynamicalConfinement",
        "PrimeHamiltonian.BandedPrimeRealization",
        "PrimeHamiltonian.PrimeBandedSpectrum",
    ])
    require(not ext_dev and len(ext_loc) >= 34, f"Extension closure mismatch: {len(ext_loc)} local, {len(ext_dev)} dev")
    all_loc, all_dev = closure([
        "Audit.CompactAudit",
        "Audit.SignedAudit",
        "Applied.Solution",
        "Applied.SignedApplied",
        "Applied.ModularEndpointApplied",
        "Applied.PrimeHamiltonianApplied",
        "ModularEndpoint.Sylvester",
        "ModularEndpoint.ObliqueProjection",
        "ModularEndpoint.SpectralEndpoint",
        "ModularEndpoint.PolarTransport",
        "ModularEndpoint.BlockDecoupling",
        "ModularEndpoint.PolarInterpolation",
        "ModularEndpoint.DuhamelConvergence",
        "ModularEndpoint.DyadicPathAssembly",
        "ModularEndpoint.ModelSpaceBridge",
        "ModularEndpoint.ZetaScatteringInner",
        "ModularEndpoint.ScatteringInnerProperties",
        "ModularEndpoint.HardyModelSpace",
        "ModularEndpoint.UnboundedNormalEndpoint",
        "PrimeHamiltonian.RotationStencil",
        "PrimeHamiltonian.PowersStormer",
        "PrimeHamiltonian.NewtonPeeling",
        "PrimeHamiltonian.FiniteGroupReduction",
        "PrimeHamiltonian.JacksonSeparation",
        "PrimeHamiltonian.SiteConfinement",
        "PrimeHamiltonian.TauberianSmoothing",
        "PrimeHamiltonian.WaveTraceBridge",
        "PrimeHamiltonian.FiniteProgram",
        "PrimeHamiltonian.LimitOperator",
        "PrimeHamiltonian.WaveTraceConverse",
        "PrimeHamiltonian.BandedAssembly",
        "PrimeHamiltonian.SpectralEquivalences",
        "PrimeHamiltonian.ConcreteBandedOperator",
        "PrimeHamiltonian.BrickworkUnitary",
        "PrimeHamiltonian.PrimeBandedNatural",
        "PrimeHamiltonian.UnboundedChiralHamiltonian",
        "PrimeHamiltonian.DynamicalConfinement",
        "PrimeHamiltonian.BandedPrimeRealization",
        "PrimeHamiltonian.PrimeBandedSpectrum",
    ])
    require(len(all_loc) == 99 and len(all_dev) == 26, f"Combined closure mismatch: {len(all_loc)} local, {len(all_dev)} dev")

    import tomllib

    lf = tomllib.loads((ROOT / "lakefile.toml").read_text(encoding="utf-8"))
    check_library_layout(lf)
    members = {m: declared_names(strip_lean_comments(p.read_text(encoding="utf-8"))) for m, p in source_map.items()}
    check_comparators(local_graph, members)
    check_paper_map(json.loads((ROOT / "paper_lean_map.json").read_text(encoding="utf-8")), members)
    require(snapshot_pin(list(source_map.values()) + [ROOT / n for n in
            ("lean-toolchain", "lakefile.toml", "lake-manifest.json")]) == SOURCE_PIN,
            "Lean source/configuration differs from the reviewed tag")
    print(
        f"[2/6] PASS: Import DAG acyclic and layer-clean (58 PrimeJacobi Mathlib-only + 34 extension Mathlib-only, 99 combined + 26 upstream Development.*); tomllib verified all 99 lakefile.toml roots."
    )


def check_sorry_and_axioms(source_map: dict[str, Path]) -> None:
    ch_path = source_map["Challenge"]
    ch_lines = ch_path.read_text(encoding="utf-8").splitlines()
    require(
        sha256(ch_path) == CHALLENGE_SHA256,
        f"Challenge.lean SHA-256 modified! Expected {CHALLENGE_SHA256}, got {sha256(ch_path)}",
    )
    sorry_lines = [i + 1 for i, line in enumerate(ch_lines) if re.search(r"\bsorry\b", line)]
    require(sorry_lines == [77], f"Challenge.lean sorry lines {sorry_lines} != [77]")

    for mod, p in sorted(source_map.items()):
        if mod == "Challenge":
            continue
        code = strip_lean_comments(p.read_text(encoding="utf-8"))
        require(not re.search(r"\b(sorry|admit)\b", code), f"Unexpected sorry/admit in {p.relative_to(ROOT)}")
        require(
            not re.search(r"^\s*(?:private\s+|protected\s+)?axiom\b", code, re.M),
            f"Unexpected custom axiom in {p.relative_to(ROOT)}",
        )
    print(
        "[3/6] PASS: Challenge.lean matches untouched v1.0.0 SHA-256 (sole documented sorry at L77); no sorry/admit or custom axiom declaration matched in the 95 remaining source files."
    )


def check_transcript(version: str, filename: str, expected: tuple[int, int, int, int]) -> None:
    folder = VERIF / version
    lines = (folder / (filename + ".log")).read_text(encoding="utf-8").splitlines()
    summary = json.loads((folder / (filename + "_summary.json")).read_text(encoding="utf-8"))
    counts = [0, 0, 0, 0]
    warnings = [0, 0]
    all_reports: list[str] = []
    for line in lines:
        item = re.match(r"^\s*\[([\w.]+)\]\s+(.*)$", line)
        if not item:
            continue
        module, payload = item.groups()
        if re.search(r"\.lean:\d+:\d+: warning:", payload):
            warnings[int(module == "Applied.RHBridge")] += 1
        report = re.match(r"'(.+)' (?:depends on axioms:|does not depend on any axioms)", payload)
        if not report:
            continue
        all_reports.append(report.group(1))
        if module.startswith("ModularEndpoint."):
            counts[0] += 1
        elif module.startswith("PrimeHamiltonian."):
            counts[1] += 1
        elif module in ("Applied.PrimeHamiltonianApplied", "Applied.ModularEndpointApplied"):
            counts[2] += 1
        else:
            counts[3] += 1
    require(tuple(counts) == expected and warnings == [12, 152], f"Unexpected report inventory in {version}")
    require(sum(counts[:3]) == summary["extension_theorems_verified"], f"Summary mismatch in {version}")
    require(summary["modules_compiled_total"] == (90 if version == "v3.1.0" else 88), "Wrong module count")
    require(summary["mathlib_commit"] == MATHLIB_REV and summary["rh_commit"] == UPSTREAM_REV,
            "Dependency revision mismatch in archived summary")
    require(lines[-1] == "worker exit 0", f"Missing worker exit in {version}")
    # Printed statements can wrap over multiple log lines. Ignore the worker's
    # module prefixes when checking the printed axiom lists.
    plain = re.sub(r"(?m)^\s*\[[\w.]+\]\s+", "", "\n".join(lines))
    reports = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", plain)
    require(len(reports) + plain.count("does not depend on any axioms") == len(all_reports),
            f"Could not parse every printed axiom line in {version}")
    for body in reports:
        axioms = {item.strip() for item in body.split(",")}
        require(axioms <= ALLOWED_AXIOMS, f"Unexpected printed axiom in {version}: {axioms}")
    print(f"      {version}: {sum(counts[:3])} extension and wrapper reports, "
          f"{counts[3]} other reports, {sum(warnings)} source warning headers.")


def check_sha256sums() -> None:
    sha_files = sorted(VERIF.glob("*/SHA256SUMS"))
    require(len(sha_files) == 19, f"Expected 19 SHA256SUMS manifests (v3.1.0 + v3.0.0 + extensions-phase4 + extensions-phase23 + extensions-phase1 + v2.0.0 + 13 historical v1.0.0), found {len(sha_files)}")
    total_checked = sum(archived_pins(p.parent, p, {}) for p in sha_files)

    ext_log = (VERIF / "extensions-phase1" / "modal_verify.log").read_text(encoding="utf-8")
    require(
        "ALL 8 MODULES COMPILED WITH 0 ERRORS, 0 WARNINGS, 0 SORRY! Verified 31/31 theorems with standard axioms only." in ext_log
        and "PHASE 1 FORMALIZATION GREEN!" in ext_log,
        "Missing required Phase-1 extension verification pass lines in verification/extensions-phase1/modal_verify.log",
    )
    ext23_log = (VERIF / "extensions-phase23" / "modal_verify.log").read_text(encoding="utf-8")
    require(
        "ALL 16 EXTENSION MODULES (+ 2 BRIDGE DEPS) COMPILED WITH 0 ERRORS, 0 WARNINGS, 0 SORRY! Verified 68 theorems with standard axioms only." in ext23_log
        and "PHASES 1-3 FORMALIZATION GREEN!" in ext23_log,
        "Missing required Phases 1-3 verification pass lines in verification/extensions-phase23/modal_verify.log",
    )
    v31_log = (VERIF / "v3.1.0" / "full_90mod_v31.log").read_text(encoding="utf-8")
    require(
        "PASS ALL 90/90 MODULES (83 TIER 1 + 7 TIER 2 APPLIED, 139 EXTENSION+APPLIED THEOREMS) GREEN!" in v31_log
        and "worker exit 0" in v31_log
        and "'ModularEndpoint.Applied.coupled_modular_endpoint_unconditional' depends on axioms:" in v31_log
        and "'PrimeHamiltonian.Applied.primeHamiltonian_concrete_stage_applied' depends on axioms:" in v31_log,
        "Missing required v3.1.0 90-module verification pass lines in verification/v3.1.0/full_90mod_v31.log",
    )
    v3_log = (VERIF / "v3.0.0" / "full_88mod_v3.log").read_text(encoding="utf-8")
    require(
        "PASS ALL 88/88 MODULES (81 TIER 1 + 7 TIER 2 APPLIED, 113 EXTENSION+APPLIED THEOREMS) GREEN!" in v3_log
        and "worker exit 0" in v3_log
        and "'ModularEndpoint.Applied.abstract_modular_model_unconditional' depends on axioms:" in v3_log
        and "'PrimeHamiltonian.Applied.primeHamiltonian_applied_bundle' depends on axioms:" in v3_log,
        "Missing required v3.0.0 88-module verification pass lines in verification/v3.0.0/full_88mod_v3.log",
    )

    ext4_log = (VERIF / "extensions-phase4" / "full_84mod_phase4.log").read_text(encoding="utf-8")
    require(
        "PASS ALL 84/84 MODULES (77 TIER 1 + 7 TIER 2 APPLIED, 87 EXTENSION+APPLIED THEOREMS) GREEN!" in ext4_log
        and "worker exit 0" in ext4_log
        and "'ModularEndpoint.Applied.modular_endpoint_selfAdjoint_unconditional' depends on axioms:" in ext4_log
        and "'PrimeHamiltonian.Applied.weilPositivity_unconditional' depends on axioms:" in ext4_log,
        "Missing required Phase-4 84-module verification pass lines in verification/extensions-phase4/full_84mod_phase4.log",
    )

    v2_log = (VERIF / "v2.0.0" / "full_63mod_v2.log").read_text(encoding="utf-8")
    require(
        "PASS ALL 63/63 MODULES, 19/19 TIER 1 + 18/18 TIER 2 ASSERTIONS GREEN!" in v2_log
        and "Applied exact signed conclusion check passed" in v2_log
        and "AppliedSigned HilbertPolya.DirectSpectrum.Direct.both_from_projected old=false visited=1492589 unresolved=0 nonstandard=0 CD=0 sample=[]" in v2_log
        and "AppliedCompact old=false visited=1492283 unresolved=0 nonstandard=0 CD=0 sample=[]" in v2_log,
        "Missing required v2.0.0 verification pass lines in verification/v2.0.0/full_63mod_v2.log",
    )

    for folder_name, pin_name in (("K1510", "inputs-outputs.sha256"), ("K508T", "inputs.sha256")):
        folder = VERIF / folder_name
        total_checked += archived_pins(folder, folder / pin_name, OMITTED[folder_name])
        print(f"      {folder_name} absent in original receipt directory: {', '.join(OMITTED[folder_name])}")
    for name, stored in (("K1070DirectJoint.lean", "K1070DirectJoint.lean.txt"), ("objects.json", "objects.json")):
        require(sha256(VERIF / "DirectApplied" / stored) == OMITTED["K1510"][name],
                f"Duplicate historical input {name} does not match")
    print("      Two K1510 inputs also verified by their identical copies in DirectApplied.")
    check_transcript("v3.1.0", "full_90mod_v31", (53, 74, 12, 28))
    check_transcript("v3.0.0", "full_88mod_v3", (43, 61, 9, 28))
    evidence = [p for p in VERIF.glob("*/*") if p.is_file()]
    require(snapshot_pin(evidence) == EVIDENCE_PIN, "Historical evidence or comparator configuration changed")
    print(f"[4/6] PASS: {len(sha_files)} manifests and 2 historical pin lists, {total_checked} file references verified, 7 omissions.")


def check_offline_receipt_checkers() -> None:
    checks = [
        ("K1070", [sys.executable, "-B", "check-record.py.txt"], 0),
        ("JacobiJoint", [sys.executable, "-B", "check-record.py.txt"], 0),
        ("FormalPaths", [sys.executable, "-B", "check-record.py.txt"], 0),
        ("DirectJacobi", [sys.executable, "-B", "check-record.py.txt"], 0),
        ("DirectRevision", [sys.executable, "-B", "check-record.py.txt"], 0),
        ("DirectApplied", [sys.executable, "-B", "check-record.py.txt"], 0),
        ("SignedRevision", [sys.executable, "-B", "check-record.py.txt"], 0),
        ("SignedPair", [sys.executable, "-B", "check-record.py.txt"], 0),
        ("SignedSquare", [sys.executable, "-B", "check-record.py.txt"], 0),
        ("K496", [sys.executable, "-B", "-I", "CheckReceipts.py.txt"], 3),
        ("K508", [sys.executable, "-B", "-I", "ReadProgress.py.txt"], 3),
    ]
    for folder, cmd, exp_rc in checks:
        proc = subprocess.run(cmd, cwd=VERIF / folder, capture_output=True, text=True)
        require(
            proc.returncode == exp_rc,
            f"Checker in verification/{folder} exited {proc.returncode} (expected {exp_rc}):\n{proc.stdout}\n{proc.stderr}",
        )
    print("[5/6] PASS: 9 readers exited 0. K496 and K508 reported expected incomplete status 3.")


def check_metadata_and_privacy() -> None:
    require(
        (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip() == "leanprover/lean4:v4.36.0",
        "lean-toolchain mismatch",
    )
    lm = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    ml = [pkg for pkg in lm["packages"] if pkg["name"] == "mathlib"][0]
    require(ml["rev"] == "fc4f59e577feb1a4956671bc04ac18aaaf8cd842", "Mathlib rev mismatch")
    for req in (
        "README.md",
        "VERIFICATION.md",
        "LICENSE",
        "CITATION.cff",
        "paper_lean_map.json",
        ".gitignore",
        ".github/workflows/ci.yml",
        ".github/workflows/lean-kernels.yml",
        "verification/README.md",
    ):
        require((ROOT / req).is_file(), f"Missing required repository file: {req}")

    cff = (ROOT / "CITATION.cff").read_text(encoding="utf-8")
    for line in ("cff-version: 1.2.0", "version: 3.3.0", 'doi: "10.5281/zenodo.25677018"',
                 f'    commit: "{UPSTREAM_REV}"', f'    commit: "{MATHLIB_REV}"'):
        require(line in cff.splitlines(), f"Missing CFF record {line}")
    require(cff.count("    authors:") == 5, "CFF references need authors")
    for p in ROOT.rglob("*"):
        if ".git" in p.parts or ".lake" in p.parts:
            continue
        if not p.is_file() or p.suffix in (".gz", ".zip", ".olean", ".bin"):
            continue
        if p.name == "pack.py.txt" or p.resolve() == Path(__file__).resolve():
            continue
        txt = p.read_text(encoding="utf-8", errors="ignore")
        for pat in (
            r"/Users/[A-Za-z0-9_.-]+",
            r"/private/tmp/",
            r"sk-[A-Za-z0-9]{20,}",
            r"ghp_[A-Za-z0-9]{20,}",
            r"load[-\s]bearing",
        ):
            require(
                not re.search(pat, txt, re.I),
                f"Privacy/editorial violation ({pat}) in {p.relative_to(ROOT)}",
            )
    print("[6/6] PASS: Toolchain, lakefile.toml, lake-manifest.json, metadata files, and lexical hygiene checks passed.")


def main() -> int:
    if sys.version_info < (3, 11):
        print("ERROR: Python 3.11 or later required.", file=sys.stderr)
        return 2
    if not __debug__:
        print("ERROR: Do not run verify_export.py with python -O.", file=sys.stderr)
        return 2
    source_map = check_sources()
    check_closures_and_lakefile(source_map)
    check_sorry_and_axioms(source_map)
    check_sha256sums()
    check_offline_receipt_checkers()
    check_metadata_and_privacy()
    print("\nALL OFFLINE EXPORT CHECKS PASSED. No Lean build or kernel replay was run.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
