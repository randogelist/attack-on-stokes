# FACTOR-EXTREMA MONSTER — REPAIRED COHERENCE AUDIT

Branch: `main`  
Exact native candidate: `eef10a424e2656d351f9c9b9c12aa38f58808783`  
Request: `monster-a-tier-propdata-eef10a42-e01-r1`  
Worker: `leaner-e-01`  
Classification: `STATIC_COHERENCE_AUDIT_NOT_NATIVE_VERIFICATION`

## 1. Scope

This audit follows the Prop/data repair through every downstream theorem module
used by the decisive target:

```text
FactorExtremaMonsterATierWorkCheck
  -> FactorExtremaMonsterTerminal
      -> FactorExtremaMonsterCanonicalExact
          -> FactorExtremaMonsterCanonical
              -> FactorExtremaMonsterUniversal
                  -> FactorExtremaMonsterConcrete
                      -> FactorExtremaMonsterWellFounded
                          -> FactorExtremaMonsterSemantics
                              -> FactorExtremaStructural
```

The decisive Lake target is registered as:

```text
+FactorExtremaMonsterATierWorkCheck:leanArts
```

## 2. Repaired sort boundary

The path-bearing records are now data in `Type`:

```lean
CanonicalMonsterNormalFormData n
ExactCanonicalMonsterNormalFormData n
```

The theorem surfaces are propositions:

```lean
CanonicalMonsterNormalForm n :=
  Nonempty (CanonicalMonsterNormalFormData n)

ExactCanonicalMonsterNormalForm n :=
  Nonempty (ExactCanonicalMonsterNormalFormData n)
```

No downstream theorem projects path data directly from either proposition
wrapper. Data projections occur only from the corresponding `...Data` record.

## 3. Canonical layer

The canonical data constructor is:

```lean
canonicalMonsterNormalFormData_of_certificate
```

It chooses the already defined least-first and greatest-first well-founded
paths and proves:

```text
least factor list  = ascendingFactors n
greatest factor list = descendingFactors n
least residual list = suffixProducts (ascendingFactors n)
greatest residual list = suffixProducts (descendingFactors n)
```

It also transports the previously proved sorted-factor uniqueness to residual
data uniqueness. The proposition constructor merely wraps this data in
`Nonempty`.

The equivalence

```lean
CANONICAL_MONSTER_NORMAL_FORM_IFF_CERTIFICATE
```

eliminates `Nonempty` only into a proposition-valued goal and therefore does not
attempt forbidden data extraction from `Prop`.

## 4. Exact-canonical layer

The exact data constructor is:

```lean
exactCanonicalMonsterNormalFormData_of_canonical
```

It upgrades factor/residual equality to equality of complete path objects by:

```text
peelPath_eq_of_data_eq
wellFoundedPeelPath_eq_of_path_eq
```

All remaining structure fields after the named data fields are proofs. The
proofs use structure cases followed by proof irrelevance. Native elaboration is
still required to validate these equality proofs in the pinned compiler.

The proposition-level bridges

```lean
exactCanonicalMonsterNormalForm_of_canonical
EXACT_CANONICAL_MONSTER_NORMAL_FORM_IFF_CANONICAL
```

again eliminate `Nonempty` only into proposition-valued goals.

## 5. Downstream coherence

Static readback found no stale projection through the old Prop structure in:

```text
FactorExtremaMonsterUniversal.lean
FactorExtremaMonsterTerminal.lean
FactorExtremaMonsterTerminalWorkCheck.lean
FactorExtremaMonsterReceiverCompatibility.lean
FactorExtremaMonsterReceiverCompatibilityWorkCheck.lean
FactorExtremaMonsterDirectRootWorkCheck.lean
FactorExtremaMonsterCanonicalWorkCheck.lean
FactorExtremaMonsterCanonicalExactWorkCheck.lean
FactorExtremaMonsterATierWorkCheck.lean
```

`FactorExtremaMonsterUniversal` deals only with the conjunction package and its
named certificate. `FactorExtremaMonsterTerminal` composes proposition-valued
normal forms and equivalences. The generic receiver remains in the separate
compatibility direction and is not imported by the public theorem chain.

## 6. Decisive work-check coverage

The repaired decisive target checks both data records and both proposition
wrappers, as well as:

```text
STRUCTURAL_FACTOR_EXTREMA
all five concrete gate proofs
strict positive and rank-decreasing peel semantics
MONSTER_THEOREM_DIRECT
MONSTER_THEOREM_CERTIFICATE
MONSTER_THEOREM
MONSTER_THEOREM_CANONICAL_NORMAL_FORM
MONSTER_THEOREM_EXACT_CANONICAL_NORMAL_FORM
MONSTER_THEOREM_EXACT_CANONICAL_UNIVERSAL_ROOT
MONSTER_THEOREM_TERMINAL_ROOT
MONSTER_THEOREM_TERMINAL_POINTWISE
```

It requests theorem-level axiom readouts for the full dependency chain.

## 7. Remaining native-risk points

Static inspection cannot establish elaboration. The highest-value native checks
are:

1. the structure-case extensionality proofs for `PeelPath` and
   `WellFoundedPeelPath`;
2. definitional reduction of the canonical least/greatest factor and residual
   fields discharged by `rfl`;
3. inference of the implicit integer parameter in universal equivalence
   applications;
4. the complete transitive axiom readout under the pinned foundation.

These are all exercised by the exact decisive target.

## 8. Evidence boundary

```text
static downstream coherence: complete
exact request publication:   complete
exact binding readback:      complete
native FINISHED:             UNKNOWN
exit code:                   unobserved
declaration readout:         unobserved
axiom readout:               unobserved
final certification:         false
A-Tier promotion:            false
```

No Lean, Lake, or kernel command was run in the assistant workspace. Missing or
stale native evidence remains `UNKNOWN`.
