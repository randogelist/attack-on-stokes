#!/usr/bin/env python3
"""Profile configuration checks; no Lean, Lake, Git writes, or kernel audit."""
import unittest
import tomllib
from zeta7_nativize import PROFILES, SERIES_ROOT, STANDARD_ROOT, selected_lakefile

ORIGINAL = """name = "SelfContainedZeta7"
version = "0.1.0"
defaultTargets = ["SelfContainedZeta7"]
fixedToolchain = true

[[require]]
name = "Zeta7NativeMathlib433"
path = "native-foundation"

[[lean_lib]]
name = "Zeta7Spine"

[[lean_lib]]
name = "SelfContainedZeta7"
"""

class Profiles(unittest.TestCase):
    def test_original_is_unchanged(self):
        self.assertEqual(selected_lakefile(ORIGINAL, {}, "original"), ORIGINAL)

    def test_series_exact_roots(self):
        graph = {SERIES_ROOT: {"package": "project"},
                 "Zeta7Spine.SeriesIsolation.Value_uncompiled": {"package": "project"},
                 "Mathlib.Analysis.PSeries": {"package": "foundation"}}
        config = tomllib.loads(selected_lakefile(ORIGINAL, graph, "series"))
        self.assertEqual(config["defaultTargets"], ["Zeta7Spine"])
        self.assertEqual(config["name"], "SelfContainedZeta7")
        self.assertEqual(config["require"], tomllib.loads(ORIGINAL)["require"])
        self.assertEqual(len(config["lean_lib"]), 1)
        self.assertEqual(set(config["lean_lib"][0]["roots"]),
                         {SERIES_ROOT, "Zeta7Spine.SeriesIsolation.Value_uncompiled"})
        self.assertEqual(config["lean_lib"][0]["roots"], config["lean_lib"][0]["globs"])

    def test_standard_two_namespaces(self):
        graph = {STANDARD_ROOT: {"package": "project"},
                 "SelfContainedZeta7.StrongConditionalClosure": {"package": "project"}}
        config = tomllib.loads(selected_lakefile(ORIGINAL, graph, "standard-adapter"))
        self.assertEqual({lib["name"] for lib in config["lean_lib"]},
                         {"Zeta7Spine", "SelfContainedZeta7"})
        self.assertEqual(PROFILES["standard-adapter"][0], [STANDARD_ROOT])

    def test_changed_layout_rejected(self):
        with self.assertRaises(ValueError):
            selected_lakefile(ORIGINAL.replace('defaultTargets = ["SelfContainedZeta7"]',
                                               'defaultTargets = ["Other"]'), {}, "series")

if __name__ == "__main__":
    unittest.main()
