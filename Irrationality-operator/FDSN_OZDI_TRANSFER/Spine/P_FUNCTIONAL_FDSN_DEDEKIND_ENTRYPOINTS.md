# P-functional zero receiver: exact FDSN and Dedekind-RH entrypoints

Target: FDSN_OZDI_TRANSFER.  
Mode: B-Tier.  
Purpose: reconcile the P-functional zeroness criterion with the actual
FDSN_ARITHMETICS and DedekindRHResearch source entrypoints.  
CX policy: established literature conjectures may be explicit premises;
custom P-dependent admission properties may not be relabelled as CX.

## 1. The exact P-functional zeroness target

The current OZDI receiver uses

  coefficient(p,n)
    = Σ_(i∈p.vars) gradient(p,i)
        (-log(n+1))^(i.2)/(n+1)^(2*i.1+3),

and

  PFunctional(p,z)
    = Σ_(n≥0) coefficient(p,n) /
        (1-z/(n+1)^2).

Here p is a multivariate polynomial over Q in indices ℕ×ℕ,
gradient(p,i) is the numerical evaluation of its partial derivative
at the odd-zeta jet, and Relation(p) means evalP p=0.

The strong zero receiver is

  FunctionalAnnihilation :=
    ∀ p, Relation(p) -> ∀ z, PFunctional(p,z)=0.

The source-level R48 candidate records

  FunctionalAnnihilation ↔ OZDI.Statement.

The forward direction uses the square-pole residue/coefficient recovery
and minimal-relation gradient separation. The reverse direction is
immediate from OZDI: every relation polynomial is zero, so its
functional is zero. This equivalence is a candidate source result,
not native-verified closure; see CHECKPOINT_R48.md and the current
CX_01_OZDI spine.

A weaker sufficient receiver is local boundedness at every positive
square. If b_n=coefficient(p,n) is ℓ¹, then

  lim_(y↓0) y PFunctional(p,(N+1)^2+i y)
      = i (N+1)^2 b_N.

Thus local boundedness forces b_N=0. The quantitative kernel estimate
is already present as candidate source in S04c_KernelAssembly and
S04d_BoundaryBridge. This is the preferred residue receiver when the
admission supplies boundary boundedness.

## 2. FDSN_ARITHMETICS: exact entrypoints and the required specialization

The opt-in Lean entrypoint is

  import FDSN_ARITHMETICS.main

in package Irrationality-operator, Lake library FdsnArithmetics.
The exact public declarations include:

- FDSN_ARITHMETICS_PRIME_DERIVATION
- primeDerivation_leibniz
- primeDerivation_extract
- FDSN_ARITHMETICS_PRIME_CRITERION
- FDSN_ARITHMETICS_FDSP2_PRIME_ROWS
- FDSN_ARITHMETICS_FDSP2_ROW_ALGEBRAIC_INDEPENDENCE
- FDSN_ARITHMETICS_FDSP2_GERMS
- FDSN_ARITHMETICS
- FDSN_ARITHMETICS_FINITE_RELATIVE_RANK

The relevant generic theorem is

  FDSN_ARITHMETICS_PRIME_CRITERION :
    LinearIndependent ℂ (fun i (p : Nat.Primes) => f i p.val)
      -> AlgebraicIndependent ℂ f.

For the OZDI gradient, define the finite family of arithmetic functions

  q_(k,m)(r)=(-log r)^m/r^(2*k+3),  r≥1.

The P-functional coefficient is the shifted finite linear combination

  coefficient(p,n)=Σ_i gradient(p,i) q_i(n+1).

If the evaluated gradient vector is nonzero, the elementary
prime-asymptotic lemma gives a prime r with

  Σ_i gradient(p,i) q_i(r) != 0,

hence coefficient(p,r-1) != 0.

This is the exact FDSN-to-P-functional adapter. It uses the
prime-coordinate linear-separation content of FDSN. The generic
algebraic-independence theorem is an optional strengthening; it is not
by itself the coefficient-witness step.

**Important scope check:** the already-proved FDSP2 theorem
FDSN_ARITHMETICS_FDSP2_PRIME_ROWS concerns twistedRow ω b c.
It must not be identified with the specific family q_(k,m) without
an explicit specialization theorem matching their definitions and
parameters. If that match is unavailable, prove the finite
prime-asymptotic separation directly and use the generic FDSN
derivation criterion only where its hypotheses genuinely match.

The finite prime separation proof chooses the least k with a nonzero
gradient coefficient and, within that k, the largest m. After
multiplication by r^(2*k+3), the leading nonzero polynomial in log r
cannot be cancelled by higher-k terms O((log r)^M/r²) along unbounded
primes.

## 3. Dedekind RH: exact literature-CX entrypoint

The opt-in research entrypoint is

  import DedekindRHResearch

in package The_end_of_rh, Lake library DedekindRHResearch.

Its root imports DedekindRH.ResearchDownwards, which imports
DedekindRH.ResearchAxiom. The research declaration is

  TheEndOfRH.ResearchAxioms.RE_DEDEKIND_RH :
    TheEndOfRH.ALL_FIELD_DEDEKIND_RH.

This is an explicitly admitted research axiom for the literal
all-number-field Dedekind RH statement. It is a formalized CX premise,
not a proof of the conjecture. The recorded native work pass at
source commit 58ec124... only confirms compilation of the
axiom-relative research root; it does not certify truth or the full
transitive axiom inventory.

The statement file is DedekindRH.Statement and defines
DedekindFieldRH K using a nonvacuous analytic continuation of the
number-field zeta function and the zero-line law in the critical
strip. Specializing K=ℚ gives the classical zeta RH consequence. The
research downward module also exposes
RE_DEDEKIND_RH_TO_CLASSICAL_RH, subject to the existing cyclotomic
factorization provider RHAX06.

## 4. What Dedekind RH can enter through

There are two legitimate analytic entrypoints:

A. **Prime-power estimates.** Use the K=ℚ specialization / classical
RH consequence to obtain explicit-formula estimates for the von
Mangoldt sums. These can estimate truncation tails in the logarithmic
Euler-coordinate representation of ζ derivatives.

B. **Completed-zeta zero geometry.** Under Dedekind RH, the completed
Dedekind zeta zeros lie on the critical line. After the usual
critical-line reparameterization, this gives a real-zero entire
function. This may provide a Hermite–Biehler/de Branges input only
after the exact entire function, its order, real symmetry, and
interlacing/positivity hypotheses are established.

Neither route currently yields the P-dependent dual weak-HB condition
or local boundedness at the artificial square poles of PFunctional.
The P-functional coefficients are generally signed finite
combinations; their square-pole residues are exactly the gradient
coefficients. RH zero-location estimates do not remove a nonzero
residue at a prescribed square.

## 5. The correct P-dependent HB interface

The existing candidate definitions use

  reflect(E,z)=star(E(star z)),
  WeakHB(E): ∀ Im z>0, ‖reflect(E,z)‖≤‖E(z)‖,

and

  DualWeakHB(S) :=
    ∀ p, Relation(p) ->
      WeakHB(S*(1+i*PFunctional(p)))
      ∧ WeakHB(S*(1-i*PFunctional(p))).

If S is reflection-real and nonzero in the upper half-plane, and
PFunctional is reflection-real, the two inequalities imply equality
of the two moduli. Complex cancellation then gives

  Im(PFunctional(p,z))=0  for Im z>0.

Holomorphicity forces PFunctional to be constant; its square-pole
residues then vanish. This is the intended dual-HB receiver.

But DualWeakHB S is P-dependent and ranges over every numerical
relation p. It is not a standard RH statement and cannot itself be
introduced as a literature CX. It is equivalent in strength to the
missing receiver unless an independent theorem derives it.

The natural sine factor already present in the candidate source is

  rrSine(z)=sin(π√z)/(π√z),

with the removable value 1 at z=0. The candidate RR09–RR12 layers
establish branch-independent reflection and nonvanishing in the upper
half-plane using the native sine-zero theorem. This S is not a
Dedekind zeta function. Replacing it by a completed Dedekind xi
function would require rebuilding the square-pole cancellation and
residue identity; it is not a drop-in substitution.

## 6. Combined dependency spine

The honest combined architecture is:

  minimal numerical relation
       |
       v
  nonzero evaluated gradient
       |
       v
  FDSN prime-coordinate separation
       |
       v
  some coefficient(p,r-1) != 0
       |
       v
  PFunctional has a genuine pole at z=r²
       |
       v
  analytic receiver:
    (i) local boundedness at every square, or
    (ii) dual weak-HB for S(1±iPFunctional)
       |
       v
  residue/coefficient recovery
       |
       v
  contradiction -> OZDI.

Dedekind RH can enter only at the analytic-receiver box, through a
proved adapter from its prime-power or completed-zero consequences.
No such adapter is currently established. FDSN enters at the
prime-coordinate separation box, where the exact OZDI arithmetic
family must be matched.

## 7. Immediate work order

1. Reconcile and reuse the exact R48 P-functional source; do not
   duplicate the functional in Irrationality-operator.
2. Make the FDSN arithmetic-family adapter explicit:
   prove the prime restriction identity coefficient(p,r-1)=Σ_i a_i q_i(r)
   and match the q-family to FDSN's generic criterion or prove its
   finite prime linear independence directly.
3. Choose the Dedekind-RH route to test:
   prime-power explicit-formula estimates first; completed-zeta
   Hermite–Biehler geometry second.
4. State the exact conditional theorem as
   RE_DEDEKIND_RH -> [explicit analytic adapter] -> DualWeakHB S
   only if the adapter is actually proved. Do not assert this implication
   from RH by inspection.
5. Keep DualWeakHB S and BoundaryBounded as explicit proof
   obligations, not axioms.

No new Lean imports or Lake changes are made in this document. The
two packages have different dependency roots and must be integrated
through an explicit Lake dependency/module-glob change before a combined
native target is prepared.
