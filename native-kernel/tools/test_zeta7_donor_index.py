#!/usr/bin/env python3
"""Static donor-index regression. No Git writes, Lean or Lake."""
import unittest
from types import SimpleNamespace
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "ci"))
from zeta7_donor_index import inspect, discover, kernel_core_candidate


class Sources:
    revision = "SYNTHETIC"
    def __init__(self, data):
        self.files = {p: s.encode() for p, s in data.items()}

    def contains(self, path):
        return path in self.files

    def read(self, path):
        if path not in self.files:
            raise ValueError("missing source: " + path)
        return self.files[path]


class StaticTests(unittest.TestCase):
    def setUp(self):
        target = "import Mathlib.Data.Real.Basic\n/- theorem fake : True := trivial -/\ndef rational_floor : Nat := 1\n"
        self.path = "selfcontained zeta 7/Zeta7Spine/PolynomialLattice.lean"
        self.src = Sources({
            self.path: target,
            "native-kernel/Zeta7Native/Base.lean": "import Init.Data.Rat.Basic\ndef coefficient_eval : Nat := 1\n",
            "native-kernel/Zeta7Native/Floor.lean": "import Zeta7Native.Base\ntheorem rational_floor : True := trivial\n",
            "native-kernel/Zeta7Native/Bad.lean": "import Mathlib\ntheorem rational_floor : True := by sorry\n",
            "native-kernel/Zeta7Native/Cycle.lean": "import Zeta7Native.Cycle\ndef rational_floor : Nat := 1\n",
            "donors/Copy.lean": target,
            "donors/Axiom.lean": "import Init\naxiom rational_floor : True\n",
        })
        self.report = {"replacement_worklist": [{"module": "Zeta7Spine.PolynomialLattice",
                          "source": self.path, "external_imports": ["Mathlib.Data.Real.Basic"]}]}

    def test_comment_not_declaration(self):
        self.assertNotIn("fake", [d[1] for d in inspect(self.src.read(self.path))["decls"]])

    def test_transitive_core_and_cycle(self):
        self.assertTrue(kernel_core_candidate(self.src, "native-kernel/Zeta7Native/Floor.lean"))
        self.assertFalse(kernel_core_candidate(self.src, "native-kernel/Zeta7Native/Bad.lean"))
        self.assertFalse(kernel_core_candidate(self.src, "native-kernel/Zeta7Native/Cycle.lean"))

    def test_rank_and_exclusions(self):
        index = discover(self.src, SimpleNamespace(sources=self.src), self.report,
                         ["native-kernel/Zeta7Native/", "donors/"])
        module = "Zeta7Spine.PolynomialLattice"
        best = index["suggestions"][module][0]
        self.assertEqual(best["path"], "native-kernel/Zeta7Native/Floor.lean")
        self.assertTrue(best["core_only_transitive_candidate"])
        self.assertEqual(index["byte_identical_copies_excluded"][module], ["donors/Copy.lean"])
        self.assertIn("donors/Axiom.lean", index["skipped_files"])
        self.assertIn("native-kernel/Zeta7Native/Bad.lean", index["skipped_files"])


if __name__ == "__main__":
    unittest.main()
