# FACTOR-EXTREMA MONSTER — TERMINAL ROOT

Branch: `main`  
Target: `FactorExtrema.Monster.MONSTER_THEOREM_TERMINAL_ROOT`  
Exact native candidate: `5dcba19a096b59ba16b4e6ef3074fab893fc827f`  
Classification: `TERMINAL_ROOT_SUBMITTED_UNVERIFIED`

## 1. Terminal declaration

```lean
FactorExtrema.Monster.MONSTER_THEOREM_TERMINAL_ROOT :
  FactorExtrema.Monster.MonsterTerminalPackage
```

The package contains six receiver-free fields:

```text
UniversalConcreteMonsterTheory
UniversalConcreteMonsterCertificateTheory
UniversalExactCanonicalMonsterTheory
forall n, ConcreteMonsterPackage n iff ConcreteMonsterCertificate n
forall n > 1, ExactCanonicalMonsterNormalForm n iff ConcreteMonsterCertificate n
UniversalExactCanonicalMonsterTheory iff
  UniversalConcreteMonsterCertificateTheory
```

The pointwise readout is:

```lean
FactorExtrema.Monster.MONSTER_THEOREM_TERMINAL_POINTWISE
    {n : Nat} (hn : 1 < n) :
    ConcreteMonsterPackage n and
      ConcreteMonsterCertificate n and
      ExactCanonicalMonsterNormalForm n
```

## 2. Source dependency chain

```text
FactorExtremaMonsterTerminal
  -> FactorExtremaMonsterCanonicalExact
      -> FactorExtremaMonsterCanonical
          -> FactorExtremaMonsterUniversal
              -> FactorExtremaMonsterConcrete
                  -> FactorExtremaMonsterWellFounded
                      -> FactorExtremaMonsterSemantics
                          -> FactorExtremaStructural
```

The chain does not import `FactorExtremaMonsterSpine`.  The generic
`MonsterSpecification` receiver remains confined to the separate compatibility
module and cannot enter the terminal root transitively.

## 3. Mathematical content

For every `n > 1`, the terminal root contains:

```text
StructuralFactorPackage n
LeastPrimePeelStatement n
GreatestPrimePeelStatement n
MultiplicativeBVDescentStatement n
ArithmeticGeometrySpectralStatement n
ExplicitCollapseStatement n
```

The two ordered peeling paths are strict and well founded. Every transition
has a prime factor and satisfies:

```text
0 < next
factor * next = current
next < current
Omega(next) = Omega(current) - 1
```

Each path starts at `n`, ends at `1`, has exactly `Omega n` transitions, and
has variation exactly `Omega n`.

The ascending and descending monotone paths are canonical.  Any monotone prime
factorization with product `n` equals the corresponding standard ordered
factor list; hence its residual chain and complete `PeelPath` object are equal
to the selected canonical object.  The same holds for the complete
`WellFoundedPeelPath` certificate by proof irrelevance.

## 4. Assumption boundary

The terminal declaration has no argument.  Its pointwise components use only:

```text
n : Nat
hn : 1 < n
```

The proof route consumes no:

```text
generic gate receiver
gate typeclass argument
arbitrary Monster specification
free assembly implication
dummy gate
selected integer
theorem-equivalent premise
project research axiom declared by this package
```

## 5. Worker-1 submission

```text
request = monster-terminal-5dcba19a-e01-r1
source  = 5dcba19a096b59ba16b4e6ef3074fab893fc827f
package = attack-on-primes
target  = +FactorExtremaMonsterTerminalWorkCheck:leanArts
worker  = leaner-e-01
scheduler publication = 26287c90c88ad1ee0305e547ef1b4c38ccffb658
```

The work-check forces elaboration and `#print axioms` output for:

```text
EXACT_CANONICAL_MONSTER_NORMAL_FORM_IFF_CERTIFICATE
UNIVERSAL_EXACT_CANONICAL_MONSTER_IFF_CERTIFICATE
MONSTER_THEOREM_TERMINAL_ROOT
MONSTER_THEOREM_TERMINAL_POINTWISE
```

## 6. Evidence boundary

Static source inspection found no `sorry`, `admit`, `unsafe`, or explicit
`axiom` declaration in `FactorExtremaMonsterTerminal.lean`.  Static inspection
is not elaboration or a transitive axiom audit.

Promotion requires all of:

1. exact request/source/package/target/worker binding;
2. native `FINISHED` state;
3. native exit code `0`;
4. all required declaration readouts;
5. complete accepted axiom readouts;
6. no `sorryAx` or project research axiom;
7. accepted dependency and semantic audits;
8. an exact passing-revision freeze;
9. separate final-certification authority evidence.

Native exit zero is a work pass only.  It is not final certification, database
admission, binary publication, or A-Tier promotion. Missing or differently
bound evidence remains `UNKNOWN`.
