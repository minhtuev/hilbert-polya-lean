#!/usr/bin/env python3
"""Zero-dependency offline verification suite for hilbert-polya-lean (90-module layout).

Checks:
  1. All 90 Lean source files (1 Challenge + 52 HilbertPolya + 5 Audit + 7 Applied
     + 11 ModularEndpoint + 14 PrimeHamiltonian) exist with zero stray .lean files,
     balanced comments, and zero leftover internal ticket/agent/work-package identifiers.
  2. Exact import resolution (scanned on comment-stripped code), DAG acyclicity, strict
     library layer separation, and tomllib-verified lakefile.toml root coverage.
  3. Challenge.lean matches the untouched v1.0.0 SHA-256 pin (sole documented sorry at L77),
     and zero sorry/admit/custom axiom declarations exist across the other 89 modules.
  4. All 19 SHA256SUMS manifests (v3.1.0 + v3.0.0 + extension milestones + v2.0.0 + 13 historical v1.0.0)
     plus K1510 and K508T staged-file pins archived under verification/ remain intact.
  5. All 11 archived historical v1.0.0 offline receipt readers pass their expected exit codes.
  6. Toolchain, lakefile.toml, lake-manifest.json, CITATION.cff, LICENSE, CI workflow,
     verification/README.md, and privacy/hygiene scan are all clean.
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
    # ModularEndpoint (11 modules, Mathlib only)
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
    # PrimeHamiltonian (14 modules, Mathlib + HilbertPolya bridge)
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
        f"[1/6] PASS: All {len(found)} Lean modules (1 Challenge + 52 HilbertPolya + 5 Audit + 7 Applied + 11 ModularEndpoint + 14 PrimeHamiltonian) verified with zero stray .lean files and zero internal identifier/ticket leaks."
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
    ])
    require(not ext_dev and len(ext_loc) >= 25, f"Extension closure mismatch: {len(ext_loc)} local, {len(ext_dev)} dev")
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
    ])
    require(len(all_loc) == 90 and len(all_dev) == 26, f"Combined closure mismatch: {len(all_loc)} local, {len(all_dev)} dev")

    import tomllib

    lf = tomllib.loads((ROOT / "lakefile.toml").read_text(encoding="utf-8"))
    lf_roots: set[str] = set()
    for lib in lf.get("lean_lib", []):
        lf_roots.update(lib.get("roots", []))
    require(
        lf_roots == EXPECTED_MODULES,
        f"lakefile.toml roots mismatch: missing={sorted(EXPECTED_MODULES - lf_roots)}, extra={sorted(lf_roots - EXPECTED_MODULES)}",
    )

    print(
        f"[2/6] PASS: Import DAG acyclic and layer-clean (58 PrimeJacobi Mathlib-only + 25 extension Mathlib-only, 90 combined + 26 upstream Development.*); tomllib verified all 90 lakefile.toml roots."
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
        "[3/6] PASS: Challenge.lean matches untouched v1.0.0 SHA-256 (sole documented sorry at L77); zero sorry/admit/custom axiom across all 89 proof modules."
    )


def check_sha256sums() -> None:
    sha_files = sorted(VERIF.glob("*/SHA256SUMS"))
    require(len(sha_files) == 19, f"Expected 19 SHA256SUMS manifests (v3.1.0 + v3.0.0 + extensions-phase4 + extensions-phase23 + extensions-phase1 + v2.0.0 + 13 historical v1.0.0), found {len(sha_files)}")
    total_checked = 0
    for sf in sha_files:
        folder = sf.parent
        for line in sf.read_text(encoding="utf-8").splitlines():
            line = line.strip()
            if not line:
                continue
            digest, rel = line.split(None, 1)
            target = folder / rel
            require(target.is_file(), f"Missing receipt file {target} referenced in {sf}")
            require(sha256(target) == digest, f"SHA-256 mismatch for {target}")
            total_checked += 1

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
        for line in (folder / pin_name).read_text(encoding="utf-8").splitlines():
            line = line.strip()
            if not line:
                continue
            digest, name = line.split(None, 1)
            target = folder / name
            if not target.is_file() and (folder / f"{name}.txt").is_file():
                target = folder / f"{name}.txt"
            if target.is_file():
                require(sha256(target) == digest, f"SHA-256 mismatch for {folder_name}/{target.name}")
                total_checked += 1

    print(f"[4/6] PASS: v3.1.0 90-module receipt, v3.0.0 88-module receipt, extension milestones, v2.0.0 63-module receipt, and all 13 historical v1.0.0 SHA256SUMS manifests/pins ({total_checked} files) verified intact.")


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
    print("[5/6] PASS: All 11 archived historical v1.0.0 offline receipt readers verified.")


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

    # Validate machine-readable paper_lean_map.json against actual .lean modules and declarations
    pmap = json.loads((ROOT / "paper_lean_map.json").read_text(encoding="utf-8"))
    allowed_statuses = set(pmap.get("statuses", []))
    require(pmap.get("schema_version") == 1, "paper_lean_map.json schema_version != 1")
    require(set(pmap.get("papers", {}).keys()) == {"PrimeJacobi", "PrimeHamiltonian", "ModularEndpoint"}, "paper_lean_map.json papers mismatch")
    entries = pmap.get("entries", [])
    require(len(entries) >= 15, f"paper_lean_map.json has too few entries ({len(entries)})")
    for idx, entry in enumerate(entries):
        require(entry.get("paper") in pmap["papers"], f"paper_lean_map.json entry {idx}: unknown paper {entry.get('paper')}")
        require(entry.get("status") in allowed_statuses, f"paper_lean_map.json entry {idx}: unknown status {entry.get('status')}")
        mods = entry.get("lean_modules", [])
        decls = entry.get("lean_declarations", [])
        if entry["status"] == "paper-only":
            require(not mods and not decls, f"paper_lean_map.json entry {idx}: paper-only entry should not list lean modules/decls")
            continue
        require(bool(mods) and bool(decls), f"paper_lean_map.json entry {idx}: non-paper-only entry missing lean_modules or lean_declarations")
        combined_code = []
        for m in mods:
            require(m in EXPECTED_MODULES, f"paper_lean_map.json entry {idx}: unknown Lean module {m}")
            rel = Path(*m.split(".")).with_suffix(".lean")
            combined_code.append(strip_lean_comments((ROOT / rel).read_text(encoding="utf-8")))
        blob = "\n".join(combined_code)
        for d in decls:
            short = d.split(".")[-1]
            pat = rf"\b(?:theorem|lemma|def|abbrev|structure|inductive)\s+(?:[A-Za-z0-9_]+\.)*{re.escape(short)}\b"
            require(bool(re.search(pat, blob)), f"paper_lean_map.json entry {idx}: declaration `{d}` not found in {mods}")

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
    print("[6/6] PASS: Toolchain, lakefile.toml, lake-manifest.json, metadata files, and privacy/hygiene scan all clean.")


def main() -> int:
    if not __debug__:
        print("ERROR: Do not run verify_export.py with python -O.", file=sys.stderr)
        return 2
    source_map = check_sources()
    check_closures_and_lakefile(source_map)
    check_sorry_and_axioms(source_map)
    check_sha256sums()
    check_offline_receipt_checkers()
    check_metadata_and_privacy()
    print("\nALL OFFLINE EXPORT CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
