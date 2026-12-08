# FACTOR-EXTREMA MONSTER — DIRECT TERMINAL ROOT

Branch: `main`  
Target: `FactorExtrema.Monster.MONSTER_THEOREM`  
Classification: `DIRECT_TERMINAL_ROOT_SUBMITTED_UNVERIFIED`

## Exact source and request

```text
source  = 0a49f9012cc3f597af30bd43f8958bd7fa5785c8
request = monster-direct-terminal-0a49f901-e01-r1
worker  = leaner-e-01
target  = +FactorExtremaMonsterConcreteWorkCheck:leanArts
```

Scheduler publication:

```text
6aecaf80c25dbcf18c01fb3b14546e11a41fc079
```

## Direct public route

The public theorem is now discharged directly:

```lean
FactorExtrema.Monster.MONSTER_THEOREM_DIRECT
FactorExtrema.Monster.MONSTER_THEOREM
```

The direct route invokes exactly:

```text
STRUCTURAL_FACTOR_EXTREMA
LEAST_PRIME_PEEL_GATE_PROOF
GREATEST_PRIME_PEEL_GATE_PROOF
MULTIPLICATIVE_BV_DESCENT_GATE_PROOF
ARITHMETIC_GEOMETRY_SPECTRAL_GATE_PROOF
EXPLICIT_COLLAPSE_GATE_PROOF
```

It does not use typeclass inference, an arbitrary `MonsterSpecification`, or
the generic receiver. The generic receiver remains available and is flattened
separately by:

```lean
MONSTER_THEOREM_FROM_CONCRETE_RECEIVER
```

so the reusable receiver route and direct route can both be inspected.

## Named certificate

The named-field package is:

```lean
FactorExtrema.Monster.ConcreteMonsterCertificate
FactorExtrema.Monster.MONSTER_THEOREM_CERTIFICATE
```

Its fields are:

```text
structural
leastPrimePeel
greatestPrimePeel
multiplicativeBVDescent
arithmeticGeometrySpectral
explicitCollapse
```

The existing conjunction form `ConcreteMonsterPackage` is retained for
compatibility.

## Exact multiplicative path semantics

Each path has an explicit transition list. Every transition carries:

```text
factor
current
next
factor * next = current
```

The work-check now verifies:

```text
initial residual = n
terminal residual = 1
every transition factor is prime
least-path step count = Ω n
greatest-path step count = Ω n
least-path variation = Ω n
greatest-path variation = Ω n
```

The least path uses nondecreasing prime factors; the greatest path uses the
same factor multiset in nonincreasing order. Every residual divides the source
integer.

## Native readout required

The work-check requests declaration and axiom readouts for the terminal-
residual theorem, transition-factor theorem, path step equations, both paths,
the bounded-descent witness, all five gate proofs, the receiver cross-check,
the direct root, the named certificate, and the public root.

Promotion remains blocked until the exact request-bound evidence establishes:

1. `FINISHED`;
2. exit code `0`;
3. all expected declaration output;
4. complete acceptable `#print axioms` output;
5. no `sorryAx` or project research axiom;
6. accepted semantic and dependency audits;
7. exact passing-revision freeze;
8. separate final certification.

A native work pass is not database admission or binary publication. Missing or
unbound evidence remains `UNKNOWN`.
