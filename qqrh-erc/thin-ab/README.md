# QQRH Thin A/B native work check

The `source` directory preserves the 872 Lean files in
`QQRH-Thin-AB-4548d32b.zip`. Its path dependencies point to the existing
repository copy of NativeMathlib433. The [archive notes](source/README.md)
describe the reduced imports and the separate audit module.

The explicit `qqrhThinAB` action is scoped to the Leaner 6 request and
its checked-out revision. The controller selects compatible native caches.
Probes can restore both project and library artifacts with building disabled.
The build phase verifies the toolchain and eight dependency revisions, then
requires all 587 directly imported Mathlib modules and their dependencies
to resolve offline with rebuilding disabled. A miss stops the check.

Only the following targets are requested from the Thin Part A workspace.

- `+QQRH_PartA.Combined:leanArts` checks the original fixed-score Part A/B proof.
- `+QQRH_PartA.Audit:leanArts` checks the downstream corollaries and unified statement.

Lake may rebuild affected project modules. The action requires the compiled
entries and the standard axiom reports for the two parts, the cofinal premise,
`partAB` and `unified`. A successful native work check is separate from
certification. This target does not run an exporter or measure ERC.
