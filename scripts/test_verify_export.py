"""Negative checks on temporary data only. Run with python3 -B scripts/test_verify_export.py."""
from __future__ import annotations

import contextlib
import copy
import hashlib
import io
import json
from pathlib import Path
import tempfile
import unittest
import tomllib

import verify_export as audit


class RegressionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.pmap = json.loads((audit.ROOT / "paper_lean_map.json").read_text(encoding="utf-8"))
        with contextlib.redirect_stdout(io.StringIO()):
            cls.sources = audit.check_sources()
        cls.members = {m: audit.declared_names(audit.strip_lean_comments(p.read_text(encoding="utf-8")))
                       for m, p in cls.sources.items()}

    def rejected(self, match, func, *args):
        messages = io.StringIO()
        with self.assertRaises(SystemExit) as error, contextlib.redirect_stderr(messages):
            func(*args)
        self.assertEqual(error.exception.code, 1)
        self.assertIn(match, messages.getvalue())

    def test_metadata_and_qualified_names(self):
        audit.check_paper_map(self.pmap, self.members)
        for key in ("source_commit", "upstream_rh_rev", "mathlib_rev", "lean_toolchain", "version"):
            with self.subTest(key=key):
                changed = dict(self.pmap, **{key: "different"})
                self.rejected(key, audit.check_paper_map, changed, self.members)
        for key in ("permitted_axioms", "statuses"):
            bad = dict(self.pmap, **{key: [*self.pmap[key], "fabricated"]})
            self.rejected("Unexpected", audit.check_paper_map, bad, self.members)
        for name in ("Unrelated.primeJacobiG", "primeJacobiG"):
            bad = copy.deepcopy(self.pmap)
            bad["entries"][0]["lean_declarations"][0] = name
            self.rejected("qualified declaration", audit.check_paper_map, bad, self.members)
        bad = copy.deepcopy(self.pmap)
        bad["entries"][0]["status"] = "conditional"
        self.rejected("Reviewed references", audit.check_paper_map, bad, self.members)

    def test_missing_and_altered_pins(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            pinned = root / "pins"
            data = b"data"
            h = hashlib.sha256(data).hexdigest()
            text = f"{h}  present\n{h}  detached\n"
            pinned.write_text(text)
            payload = root / "present.txt"
            payload.write_bytes(data)
            allowed = {"detached": h}
            self.assertEqual(audit.archived_pins(root, pinned, allowed), 1)
            self.rejected("omission set", audit.archived_pins, root, pinned, {})
            self.rejected("omission set", audit.archived_pins, root, pinned, {"detached": "0" * 64})
            payload.write_bytes(data + b".")
            self.rejected("SHA-256 mismatch", audit.archived_pins, root, pinned, allowed)
            payload.rename(root / "elsewhere")
            self.rejected("omission set", audit.archived_pins, root, pinned, allowed)
            for record in ("present", "../external", "/absolute"):
                pinned.write_text(text + f"{h}  {record}\n")
                self.rejected("duplicate path", audit.archived_pins, root, pinned, allowed)

    def test_wrong_library_correct_union(self):
        data = (audit.ROOT / "lakefile.toml").read_text()
        a, b = "PrimeHamiltonian.RotationStencil", "ModularEndpoint.Sylvester"
        self.assertIn(a, data)
        self.assertIn(b, data)
        swapped = data.replace(a, "tmp.root").replace(b, a).replace("tmp.root", b)
        self.rejected("Bad roots", audit.check_library_layout, tomllib.loads(swapped))

    def test_qualified_index_ignores_comments_and_strings(self):
        code = (
            "namespace Root\nsection X\n"
            "/- outer /- nested -/\n theorem Wrong : False -/\n"
            'def str := "\ntheorem Fake : True\n"\n'
            "theorem Yes : True := trivial\nend X\nend Root\n"
        )
        self.assertEqual(audit.declared_names(audit.strip_lean_comments(code)), {"Root.Yes", "Root.str"})

    def test_configuration_drift(self):
        data = (audit.ROOT / "lakefile.toml").read_text()
        altered = data.replace("autoImplicit = false", "autoImplicit = true")
        self.rejected("implicit options", audit.check_library_layout, tomllib.loads(altered))


if __name__ == "__main__":
    unittest.main()
