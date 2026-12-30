# Collatz Frontier A archive

The Lake library `FrontierArchive` checks the restored developments from 33
releases in the Collatz and Mazur backup. It uses Lean 4.33.0 and the same
local Mathlib package as [the zero-density project](../frontier-a-zero-density).
Its recursive glob builds each module separately. Several releases reuse
declaration names with different definitions, so import one development at a time.

[releases.json](releases.json) maps every release to its entry modules and
every original module name to its integrated name. The sources came from
`volumes/Lean-ZIPs-Collatz-and-Mazur.zip` in `LEAN_MASTER_2026-12-02.zip`.
The original 458 Lean file entries include repeated files. Releases may
share a module when both its source and resolved imports agree. The map
includes four extra dependencies for each of the two finite bridges.
For an individual native work check, use a listed root such as
`+FrontierArchive.Canonical.Equivalence:leanArts`.

| Development | Entry point |
| --- | --- |
| Restart layers and the cofinal bound | [Canonical](FrontierArchive/Canonical/Equivalence.lean) |
| Count envelopes and localization | [Construction](FrontierArchive/ConstructionFix/Main.lean) |
| Finite depth and affine cells | [Finite checker](FrontierArchive/FiniteChecker/Main.lean) |
| Transfer between shallow layers and the deep tail | [Transport](FrontierArchive/TransportFix2/Equivalence.lean) |
| Finite certificates and the literature inputs | [Anchor](FrontierArchive/Anchor/Probe.lean) |
| Superdyadic counting | [Crown](FrontierArchive/Crown/Main.lean) |
| First-passage operator | [Deployment](FrontierArchive/Deployment/FrontierADeployment.lean) |

## Scope of the restoration

- Source paths and local imports carry the `FrontierArchive` prefix. Broad
  Mathlib imports use [focused imports](FrontierArchive/Imports.lean).
- Restart and discharge proofs use the archived Transport or Three File
  corrections for their own iteration definitions. The localization and
  construction modules incorporate the later summation and cutoff fixes.
- Construction FIX3 expresses the certificate in a conjunction as
  `Nonempty FrontierALocalizationCertificate`. The earlier conjunction had a
  type in a proposition position. The separate function constructing the
  certificate remains available.
- The affine checker uses the v0.3.1 repair and explicit congruence for the
  slope and bias. The rail search uses the exported affine lemmas and
  search algebra from the checker release.
- The finite bridges use the v0.2.6 import and structure-valued anchor
  corrections. Their four density modules come from
  `COROLATZ/COLLATZ_DENSITY_CLOSURE_LEAN_v0_1_3.zip`, with the archived
  conditional rewrite compatibility patch applied. The standalone
  `PatchSource` utility is compiled as a module and is never executed.

## Mathematical status

The releases contain different formulations of Frontier A. Some use a
restart-layer maximum, others an interchange of a supremum and a lower
limit. Read the premises of the selected result. The literature modules
retain explicit Mazur predecessor-density and Tao logarithmic-density
axioms where used. A successful build checks the integrated sources and
does not establish these axioms, the remaining analytic bounds or universal
Collatz convergence. It also does not verify each unmodified historical ZIP.
