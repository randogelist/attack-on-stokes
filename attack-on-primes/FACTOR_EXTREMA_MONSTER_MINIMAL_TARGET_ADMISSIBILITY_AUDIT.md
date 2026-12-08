# FACTOR-EXTREMA MONSTER — MINIMAL TARGET ADMISSIBILITY AUDIT

Branch: `main`  
Target: `A-Tier`  
Public declaration: `FactorExtrema.Monster.MONSTER_THEOREM`  
Exact request source: `5e76ead1b4e692ac7585edc74f349d76ac307ef4`  
Request: `monster-public-root-minimal-5e76ead1-e01-r1`  
Assigned worker: `leaner-e-01`  
Classification: `STATIC_TARGET_ADMISSIBILITY_AUDIT_NOT_NATIVE_VERIFICATION`

## 1. Minimal module

The decisive work-check is the source module:

```text
attack-on-primes/FactorExtremaMonsterConcrete/PublicRootWorkCheck.lean
```

Its Lean module name is:

```text
FactorExtremaMonsterConcrete.PublicRootWorkCheck
```

It imports only `FactorExtremaMonsterConcrete` and contains exactly one
arbitrary pointwise application of the public theorem, one declaration
readout, and one transitive axiom readout:

```lean
example {n : ℕ} (hn : 1 < n) :
    ConcreteMonsterPackage n :=
  MONSTER_THEOREM hn

#check @FactorExtrema.Monster.MONSTER_THEOREM
#print axioms FactorExtrema.Monster.MONSTER_THEOREM
```

## 2. Parent library registration

The package already registers:

```toml
[[lean_lib]]
name = "FactorExtremaMonsterConcrete"
```

No new library registration is needed for the dotted submodule.

Under Lean/Lake `v4.33.0`, `LeanLibConfig` defaults to:

```lean
roots := #[name]
globs := roots.map Glob.one
```

The same configuration states that submodules of a root are part of the
library. Its buildability test accepts a module when a configured root is a
prefix of the module name and the root itself matches the library glob.
Therefore:

```text
FactorExtremaMonsterConcrete
  is a configured root, and
FactorExtremaMonsterConcrete.PublicRootWorkCheck
  is a buildable submodule of that root.
```

## 3. Exact Lake target resolution

Lake `v4.33.0` parses a target beginning with `+` as an explicit module name.
It calls `findTargetModule?` and resolves the module if it belongs to the
workspace target map.

A target suffix after `:` is parsed as a facet name. For a module target,
`leanArts` is resolved through the module-facet configuration.

Hence the request target:

```text
+FactorExtremaMonsterConcrete.PublicRootWorkCheck:leanArts
```

has the exact interpretation:

```text
module = FactorExtremaMonsterConcrete.PublicRootWorkCheck
facet  = leanArts
```

This is not dependent on a custom target declaration or a second `lean_lib`.

## 4. Scheduler admissibility

The private scheduler accepts target names with dotted module components and
an optional facet. Existing scheduler requests use the same dotted-module
shape, for example:

```text
+SiegUndHeilConditional.Core:leanArts
```

The Monster request also satisfies the ordinary five-field request schema:

```text
repository = randogelist/attack-on-stokes
commit     = 5e76ead1b4e692ac7585edc74f349d76ac307ef4
package    = attack-on-primes
target     = +FactorExtremaMonsterConcrete.PublicRootWorkCheck:leanArts
worker     = leaner-e-01
```

It does not use the separately restricted `sieg-` request prefix.

## 5. Source identity after submission

Static GitHub readback at later `main` revision
`22b94f72fe80ea7141eb18b61f1191766f0fdc1e` found the submitted minimal module
and its four project dependencies unchanged:

```text
FactorExtremaMonsterConcrete.PublicRootWorkCheck
FactorExtremaMonsterConcrete
FactorExtremaMonsterWellFounded
FactorExtremaMonsterSemantics
FactorExtremaStructural
```

The request remains correctly pinned to its original source revision. Following
later unrelated `main` commits is unnecessary for this native check.

## 6. Evidence boundary

This audit establishes only that the named minimal target is statically
well-formed under the pinned Lake target model and accepted by the scheduler
schema. It does not establish:

```text
scheduler pickup
native execution
Lean elaboration
FINISHED
exit code 0
declaration output
axiom output
native work pass
final certification
A-Tier promotion
```

Those remain governed by the exact request-bound native diagnostics record.
