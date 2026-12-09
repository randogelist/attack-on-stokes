# AbelianDedekindRH

Dedekind RH restricted to finite abelian extensions of Q.

## Lean source

- [FromGalois.lean ](FromGalois.lean)
- [Statement.lean ](Statement.lean)

This directory owns the declarations and incoming proof ribs. Shared family
data and provider contracts remain in `TheEndOfRH/Core` and
`TheEndOfRH/Providers`. Older nested module paths remain import-only facades.
The current reorganization is source-only; historical native work passes
remain bound to the exact source revisions in [CYCLE_03.md](../CYCLE_03.md).
No new RH-level premise or native certification is introduced.
