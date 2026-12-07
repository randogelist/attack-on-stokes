# Collatz A-Tier certificate spine

Status: **prepared source candidate; native verification not yet submitted**.

This spine is an auxiliary universal-closure route inside `attack-on-collatz`.
It does not replace the existing `AHVRPNT_COLLATZ_TOTAL_VARIATION` frontier,
change the root MMSM project goal, or claim an unconditional Collatz proof.

## Exact source endpoints

- Package: `attack-on-collatz`
- Lake target: `+AttackOnCollatz.CertificateSpine:leanArts`
- Proof-carrying root:
  `AttackOnCollatz.COLLATZ_A_TIER_CERTIFICATE_SOUNDNESS`
- Boolean-checked raw root:
  `AttackOnCollatz.COLLATZ_A_TIER_RAW_CERTIFICATE_SOUNDNESS`
- Expanded theorem:
  `AttackOnCollatz.COLLATZ_FROM_BASIN_PRIMES_AND_STRICT_PRIME_DESCENT`

The proof-carrying root has the type

```text
Certificate.ATierCertificateSystem
  -> Certificate.PositiveCollatz
```

where `PositiveCollatz` is the literal statement that every positive natural
number reaches `1` under the package's shortcut map.

## Proof-carrying inputs

The system contains exactly two global generators.

### 1. Basin-prime generator

```text
forall a > 0, a mod 3 != 0,
  BasinPrimeCert a
```

A `BasinPrimeCert a` stores a prime `p`, a finite step count, and the checked
identity `iterate steps p = a`. This is the intended receiving interface for
the Mazur-predecessor/AHVRPNT branch. The current spine does not assert that
AHVRPNT already constructs this generator.

### 2. Strict prime-descent generator

```text
forall prime p > 2,
  PrimeDescentCert p
```

A `PrimeDescentCert p` stores a strictly smaller prime `q` and finite times
`r,s` satisfying `iterate r p = iterate s q`. A stronger direct-hit format is
also provided. This is the intended receiving interface for the prime-support,
prime-root, or finite prime-defect-majorant branch.

## Closed internally

The source proves the following logical kernel, without importing the
unresolved analytic frontier:

1. finite reachability is transitive;
2. every forward tail of an orbit reaching `1` also reaches `1`;
3. convergence transfers across a finite coalescence witness;
4. every positive input has a finite iterate not divisible by `3`;
5. strict smaller-prime coalescence closes all primes by strong induction;
6. a basin-prime certificate transfers prime convergence to its basin target;
7. the two global generators imply the full positive Collatz statement.

The data-only structures `RawBasinPrimeCert`, `RawPrimeDescentCert`, and
`RawDirectPrimeDescentCert` have Boolean checkers and soundness theorems.
Checked raw generator structures lift streams of untrusted finite data into
the proof-carrying generators, and the raw root theorem consumes those lifted
streams. The checker layer does not prove that a finite global stream exists.

## Integrated first-return alternative

A second finite-object route is now integrated at
`AttackOnCollatz.Constructive27` and documented in `CONSTRUCTIVE_27.md`.
Its root is

```text
AttackOnCollatz.MONKS_AND_FINITE_RETURN_CERTIFICATE_27_IMPLIES_COLLATZ
```

This route replaces the two prime generators above by:

1. the two explicit `20 mod 27` capture inputs for unbounded and bad periodic
   orbits; and
2. one finite residue-state graph that covers every first return to
   `20 mod 27` and carries a strictly decreasing natural rank.

The first-return route and the basin-prime route are independent receiving
interfaces. Neither route is claimed to construct the unresolved global input
of the other.

## Remaining mathematical obligations

The soundness theorem is unconditional as a theorem schema, but existence of
its global input is not established.

- `EFFECTIVE_AHVRPNT_BASIN_PRIME`: construct a basin-prime certificate for
  every positive target not divisible by `3`. Positive natural density alone
  is insufficient; the moving Collatz selector must be shown to carry prime
  mass effectively.
- `PRIME_DEFECT_MAJORANT_CERTIFICATE`: construct strict smaller-prime
  coalescence certificates globally, or provide a finite transfer/majorant
  certificate whose checked soundness yields the same generator.
- Any Mersenne-root localization must be connected to an actual Collatz
  coalescence or descent certificate. Root density alone does not satisfy the
  second input.
- `FIRST_RETURN_27_COVERAGE_CERTIFICATE`: construct one finite modulus, rank
  table, and edge table covering every actual first return to `20 mod 27`.
- Formalize or supply the two explicit `20 mod 27` capture inputs used by the
  first-return endpoint.

## Evidence boundary

The files are source preparation unless an exact module/source pair is listed
with separate native evidence. No assistant-local Lean or Lake execution,
kernel audit, hashing, cache mutation, provider-pin change, final
certification, database admission, or binary publication is authorized by this
record. Native execution requires a fresh immutable request bound to the exact
published source commit, package, target, and an explicitly assigned
`leaner-e` worker. Component work-pass evidence for the first-return route is
recorded separately in `constructive-27.json` and is not final certification.
