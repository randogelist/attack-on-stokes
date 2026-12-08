# FACTOR-EXTREMA MONSTER — PROP/DATA REPAIR

Branch: `main`  
Repaired source candidate: `eef10a424e2656d351f9c9b9c12aa38f58808783`  
Worker: `leaner-e-01`  
Request: `monster-a-tier-propdata-eef10a42-e01-r1`

## 1. Static blocker found

The prior canonical layer declared:

```lean
structure CanonicalMonsterNormalForm (n : ℕ) : Prop where
  certificate : ConcreteMonsterCertificate n
  least : WellFoundedPeelPath n
  greatest : WellFoundedPeelPath n
  ...
```

`WellFoundedPeelPath n` is data in `Type`, not a proposition. A proposition-
valued structure cannot expose ordinary projections to such data fields. The
previous candidate therefore had a source-level elaboration blocker independent
of the mathematical content.

The earlier native requests remain immutable historical requests. They are not
accepted as evidence for the repaired candidate.

## 2. Repair

The data-bearing records now live in `Type`:

```lean
CanonicalMonsterNormalFormData n
ExactCanonicalMonsterNormalFormData n
```

The public theorem surfaces remain propositions through `Nonempty` wrappers:

```lean
def CanonicalMonsterNormalForm (n : ℕ) : Prop :=
  Nonempty (CanonicalMonsterNormalFormData n)

def ExactCanonicalMonsterNormalForm (n : ℕ) : Prop :=
  Nonempty (ExactCanonicalMonsterNormalFormData n)
```

This separation preserves all path objects and all uniqueness fields while
keeping the theorem roots proposition-valued.

## 3. Preserved theorem chain

The following public declarations retain their logical roles:

```text
MONSTER_THEOREM_CANONICAL_NORMAL_FORM
CANONICAL_MONSTER_NORMAL_FORM_IFF_CERTIFICATE
MONSTER_THEOREM_CANONICAL_UNIVERSAL_ROOT
UNIVERSAL_CANONICAL_MONSTER_IFF_CERTIFICATE

MONSTER_THEOREM_EXACT_CANONICAL_NORMAL_FORM
EXACT_CANONICAL_MONSTER_NORMAL_FORM_IFF_CANONICAL
MONSTER_THEOREM_EXACT_CANONICAL_UNIVERSAL_ROOT
UNIVERSAL_EXACT_CANONICAL_MONSTER_IFF_CANONICAL

MONSTER_THEOREM_TERMINAL_ROOT
MONSTER_THEOREM_TERMINAL_POINTWISE
```

No new arithmetic, spectral, collapse, descent, or target-equivalent premise
was added.

## 4. Expanded decisive work check

`FactorExtremaMonsterATierWorkCheck.lean` now checks both data records and both
proposition wrappers, in addition to the structural base, five concrete gate
proofs, strict descent, public theorem, exact-canonical universal root, and
terminal package.

The exact native binding is:

```text
repository = randogelist/attack-on-stokes
source     = eef10a424e2656d351f9c9b9c12aa38f58808783
package    = attack-on-primes
target     = +FactorExtremaMonsterATierWorkCheck:leanArts
worker     = leaner-e-01
request    = monster-a-tier-propdata-eef10a42-e01-r1
```

## 5. Evidence boundary

Current status:

```text
source repair:          complete
request publication:    complete
exact request readback: complete
native FINISHED:        UNKNOWN
exit code:              unobserved
declaration readout:    unobserved
axiom readout:          unobserved
final certification:    false
A-Tier promotion:       false
```

Prepared source is not a verified proof. A native exit-zero receipt would be a
work pass only; final certification, database admission, and publication remain
separate evidence stages.
