# Attack on Collatz — Frontier 2026

**Primary target:** `AHVRPNT_COLLATZ_TOTAL_VARIATION`, weaker than universal
Collatz closure and aimed at quantitative prime–integer distribution
information. This auxiliary folder does not change the root MMSM project goal.

Let T(n) = n/2 for even n, (3n+1)/2 for odd n, and mu(n) be the actual
minimum of the infinite forward orbit. For X >= 2, let P_X and Q_X be the
laws of mu(n) for a uniformly sampled integer n in [1,X] and a uniformly
sampled prime p <= X, respectively.

Proposed conditional theorem: for some C > 0 and X0 >= 16, every X >= X0
satisfies

    sum_k |P_X(k) - Q_X(k)| <= C sqrt(log log X / log X).

Equivalently, the same bound holds uniformly for the difference of the
expectations of every g : N -> [-1,1]. We formalize the bounded-observable
version first; the finite-support duality is a separate elementary lemma.
This is the L1 distance (twice conventional total variation). It does not
assert natural-density almost-boundedness or convergence to one.

## Frontier A sources

The [zero-density package](frontier-a-zero-density/FrontierAZeroDensity.lean)
checks the conditional closure for the actual restart profile.
The [Frontier A archive](frontier-a-archive/README.md) contains separate
Lean developments for transport, localization, finite certificates and
superdyadic counting, with an index by original release.

## Constructive first-return subtrack

A separate constructive closure track is now integrated into the root package
without replacing the primary total-variation target.

The root entrypoint imports `AttackOnCollatz.Constructive27`, which exposes

    AttackOnCollatz.MONKS_AND_FINITE_RETURN_CERTIFICATE_27_IMPLIES_COLLATZ

The theorem states that the following three inputs imply universal convergence
for the root package's shortcut map:

1. every unbounded positive orbit hits `20 mod 27`;
2. every bad positive periodic orbit hits `20 mod 27`;
3. one finite residue-state certificate ranks every first return to
   `20 mod 27` strictly downward.

The finite certificate contains a positive modulus, a finite natural rank
table, and a finite edge list. Its Boolean checker verifies all listed rank
inequalities. The substantive remaining obligation is to prove that every
actual first return induces one of the listed residue edges.

See:

    CONSTRUCTIVE_27.md
    constructive-27.json
    AttackOnCollatz/Constructive27.lean
    frontier-super-cofinal/FrontierSuper/Constructive27.lean

The root wrapper identifies `AttackOnCollatz.step` and
`AttackOnCollatz.iterate` with the separately developed first-return dynamics;
it does not introduce a second Collatz map or hide any capture/certificate
premise.

## Constructive certificate front door

The default package root also imports
`AttackOnCollatz.CertificateClosureCheckers`, exposing

    AttackOnCollatz.COLLATZ_A_TIER_CHECKED_RAW_CONSTRUCTIVE_CLOSURE

This is a sound receiving theorem for a checked-raw certificate system. The
finite basin records ask Lean to recompute primality and the claimed Collatz
path. The finite prime-defect graph asks Lean to exhaustively check every
listed strict rank decrease. These executable checks do not replace the two
global mathematical obligations:

1. construct an effective AHVR/Mazur basin-prime witness for every admissible
   target;
2. prove that the finite defect graph captures every unsupported prime and
   propagates every defect to a listed lower-ranked defect state.

Once those proof-carrying coverage fields are supplied, the existing
certificate spine converts the raw data into strict smaller-prime descent and
closes positive Collatz by strong induction. The root import makes this front
door part of the default `AttackOnCollatz` Lake target; it does not manufacture
either global input or claim an unconditional Collatz proof.

See:

    A_TIER_CERTIFICATE_SPINE.md
    A_TIER_CONSTRUCTIVE_CLOSURE.md
    A_TIER_RAW_CERTIFICATE_FORMAT.md
    certificate-spine.json
    certificate-closure.json
    certificate-raw-format.json
    AttackOnCollatz/CertificateClosureCheckers.lean

## Source and input architecture

    AttackOnCollatz/Definitions.lean     actual minima and exact finite laws
    AttackOnCollatz/Inputs.lean          explicit literature and arithmetic inputs
    AttackOnCollatz/ExistingEndpoints.lean  typed project-axiom aliases
    AttackOnCollatz/Transfer.lean        finite comparison and conditional capstone
    AttackOnCollatz/Constructive27.lean  integrated first-return closure wrapper
    AttackOnCollatz/CertificateClosureCheckers.lean  checked-raw certificate front door
    A_TIER_AXIOMS.md                     source provenance and open obligations
    frontier.json                        primary distribution endpoint register
    constructive-27.json                 auxiliary constructive endpoint register

The root theorem `AttackOnCollatz.AHVRPNT_COLLATZ_TOTAL_VARIATION_of_rh_inputs`
takes actual RH and all outstanding adapters explicitly. The existing
sharp-AHVRPNT axiom is not used as a substitute for RH. See the input register.

## B-Tier derivation plan

1. **Dynamical coupling.** For H = 1 + ceil((log X)^4), define
   t0 = 10 floor(log_2 X/20), t1 = floor(log_2 X/200). The exact parity
   moment gives the exceptional fraction for oddCount(t0,n) > 6(t0/10)
   at most (1/2)(59049/65536)^(t0/10). Good rows satisfy
   T^t0(n) <= (729/1024)^(t0/10)(n+2^t0). For n <= X+H, this is
   eventually below X^0.99: log(1024/729)/(20 log 2) > 0.01.
   Dyadic residue counting with Brun–Titchmarsh applies to p and p+d
   (translate the residue covers), uniformly for d <= H. Discard primes
   p <= X^0.995 using the prime-count lower bound. Before t1 every iterate
   of both starts exceeds X^0.99. Thus balanced coalescence by t1 makes
   their full orbit minima equal whenever both have a good t0 prefix.
   F01 then bounds the disagreement by
   O(sqrt(log(2+H)/log X) + X^(-eta)) for some eta > 0.
   The finite constants and this exact adapter still require proof.

2. **Arithmetic smoothing.** Define the probability law of p+d on
   [1,X+H] with independent uniform prime p <= X and shift 1 <= d <= H.
   The RH-dependent short-interval second moment for psi, after
   Cauchy–Schwarz, controls the average weighted window error by
   O(log X/sqrt H + log^2 X/H). Remove proper prime powers using their
   total contribution O(sqrt X log^2 X) at the larger cutoff.
   Replace log-prime sampling with uniform prime sampling: the mean
   absolute log-weight deviation is O(1/log X), by partial summation,
   theta(X) ~ X and the classical prime-count bounds. The endpoint
   windows contribute O(H log X/X). The resulting pure-prime window
   L1 error is O(1/log X) for this H. Proving the exact discrete
   Selberg/normalization adapters is still outstanding.

3. **Finite assembly.** For any |g| <= 1, the coupling error in expectation
   is at most twice the minimum-disagreement probability. The discrepancy
   between the shifted prime law and uniform integer law is at most their
   L1 distance, regardless of g. The source includes finite weighted-sum
   proof candidates and a conditional assembly of both controls. No
   dynamical conclusion is admitted as a global axiom.

In particular, the primary track is not a new proof of Tao's theorem or of
Collatz. The distribution-comparison statement is conditional and its novelty
relative to the full 2026 preprint is not established.

## Foundation / evidence

Lean 4.33.0, mathlib db584cd6d46c92f209a44c0f1c829460d327499d; the lockfile
uses the existing Stokes/Goldbach Langlands dependency layout. The initial
Mathlib import is intentionally broad for the source skeleton and should
be narrowed during native work.

The nested constructive modules `FirstReturn27`, `Capture27`, and the current
finite-residue `ReturnCertificate27` have exact native E-worker work passes,
recorded in `constructive-27.json`. Those passes remain work-check evidence,
not final certification. The new root `AttackOnCollatz.Constructive27` wrapper
and aggregate root target are source-integrated but have not been assigned a
native work check. The checked-raw certificate front door is source-integrated
into the aggregate root in this branch; any module or root native result must
be recorded against its exact request binding. No unconditional Collatz proof,
final certification, database admission, provider-pin change, or evidence
promotion is claimed.
