"""Check the pinned external cache indexes. No network, Lean, or archive extraction."""
from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parents[1]
INDEX = HERE / "verification" / "K365"
MANIFEST = "0289e5c3d13cebb1dc45eda64ad73571dcf94fbb5a2b5b1799bd22b8825f4d0a"
EXCLUDED = "520d8668adeaa281586ea4cc2d7942c72a4d4568947cc4a2d9bbf563fc0f01cd"
MATHLIB = "601dc72f0c835021feed88d457458bccbd61c22cf679130275d3d2cb8fd06fcc"
SOURCE_TREE = "612386007adebbfa6651fdca9b1ab8f560ab2722"
SOURCES = "770ee72dff5fa19bd0a230f403b7347b16eb580a783ed4509ca25e8c1b3defd9"


def check(ok: bool, message: str) -> None:
    if not ok:
        raise SystemExit(message)


def verify(path: Path, expected: str) -> None:
    check(path.is_file(), f"Missing file {path}")
    with path.open("rb") as f:
        check(hashlib.file_digest(f, "sha256").hexdigest() == expected, f"SHA-256 mismatch for {path}")


def inspect_indexes(manifest: Path, cache: Path | None) -> None:
    verify(manifest, MANIFEST)
    verify(INDEX / "excluded.json", EXCLUDED)
    verify(INDEX / "math.json.gz", MATHLIB)
    excluded = set(json.loads((INDEX / "excluded.json").read_bytes()))
    mathlib = json.loads(gzip.decompress((INDEX / "math.json.gz").read_bytes()))
    check(len(excluded) == 159 and len(mathlib) == 9117, "Bad exclusion or Mathlib count")
    files: set[str] = set()
    artifacts: set[str] = set()

    def record(prefix: str, key: str, digest: str) -> None:
        check(re.fullmatch(r"[0-9a-f]{16}\.ltar", key) is not None, "Bad artifact key")
        check(re.fullmatch(r"[0-9a-f]{64}", digest) is not None, "Bad artifact digest")
        check(prefix + key not in artifacts, "Duplicate cache key")
        artifacts.add(prefix + key)
        if cache is not None:
            verify(cache / (prefix + key), digest)

    for key, digest in mathlib:
        record("ml-", key, digest)
    with gzip.open(manifest, "rt", encoding="utf-8") as stream:
        head = json.loads(next(stream))
        check(head["schema"] == 1 and head["source_tree"] == SOURCE_TREE, "Source tree mismatch")
        check(head["toolchain"] == "leanprover/lean4:v4.36.0", "Toolchain mismatch")
        n = 0
        for line in stream:
            name, dep, key, digest = json.loads(line)
            n += 1
            if name in excluded:
                continue
            check(re.fullmatch(r"[0-9a-f]{16}", dep) is not None, "Bad dependency hash")
            files.add("src/" + name.replace(".", "/") + ".lean\n")
            record("", key, digest)
    check(head["modules"] == n == 149396 and len(files) == 149237, "Module count mismatch")
    check(hashlib.sha256("".join(sorted(files)).encode()).hexdigest() == SOURCES, "Source index mismatch")
    print("PASS: pinned indexes for 9,117 Mathlib and 149,237 arithmetic artifacts, 159 excluded.")
    if cache is None:
        print("Index only. No module archive bytes, declarations or proofs were checked.")
    else:
        print("All listed archive digests match. No proof was replayed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manifest", type=Path, help="Pinned compressed JSON Lines manifest")
    parser.add_argument("--cache", type=Path, help="Verify actual archives in an existing local cache as well")
    args = parser.parse_args()
    inspect_indexes(args.manifest, args.cache)
