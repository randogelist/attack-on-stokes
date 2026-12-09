# MotivicRH

Represented normalized motivic RH; exact coverage remains a separate requirement.

## Lean source

- [FromUniversal.lean ](FromUniversal.lean)
- [Statement.lean ](Statement.lean)

This directory owns the declarations and incoming proof ribs. Shared family
data and provider contracts remain in `TheEndOfRH/Core` and
`TheEndOfRH/Providers`. Older nested module paths remain import-only facades.
The current reorganization is source-only; historical native work passes
remain bound to the exact source revisions in [CYCLE_03.md](../CYCLE_03.md).
No new RH-level premise or native certification is introduced.
