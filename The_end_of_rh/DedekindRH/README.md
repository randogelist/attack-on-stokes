# DedekindRH

Represented and literal all-number-field Dedekind RH, analytic continuation and coverage.

## Lean source

- [FromGrandAndHecke.lean ](FromGrandAndHecke.lean)
- [LiteralCoverage.lean ](LiteralCoverage.lean)
- [Statement.lean ](Statement.lean)

This directory owns the declarations and incoming proof ribs. Shared family
data and provider contracts remain in `TheEndOfRH/Core` and
`TheEndOfRH/Providers`. Older nested module paths remain import-only facades.
The current reorganization is source-only; historical native work passes
remain bound to the exact source revisions in [CYCLE_03.md](../CYCLE_03.md).
No new RH-level premise or native certification is introduced.
