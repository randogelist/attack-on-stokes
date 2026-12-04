# Nativizer 04 — complete-lattice order foundation

Batch N04.4. This separate source staging tree reuses the 144-module Nativizer04 pinned Mathlib source tree, including its license, then extends it with `Mathlib.Order.CompleteLattice.Basic` and recursive Mathlib imports. The added source and graph frontier are recorded in MANIFEST.json. The selected root supports iSup/iInf bounds and congruence in the measurable-window chain. No build configuration, native compilation, live caller change, or evidence promotion is asserted during partial extraction. Non-Mathlib imports remain external.
