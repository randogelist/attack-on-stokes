import NativeImports.Frontdoor

/-!
# Stable native endpoint imports

This module is the package-level umbrella for Lean-level import links.
Downstream code can use `import NativeImports` instead of depending on the
internal proof-spine layout of each native endpoint.

Each submodule is a thin facade: it imports the original checked module and
provides stable aliases. No theorem proof is copied and no filesystem symlink
is required.
-/
