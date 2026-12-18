# Reduced P-functional receiver: FDSN obstruction and Dedekind-RH analytic entrypoint

Target: FDSN_OZDI_TRANSFER.  
Mode: B-Tier.  
Status: reduced dependency architecture; no OZDI closure claimed.  
Permitted CX: established literature conjectures, including literal
Dedekind RH. No P-dependent admission may be assumed as an independent CX.

## 1. Exact functional and coefficient equivalence

For a finite polynomial P over Q in variables X_(k,m), let

  a_(k,m) = (∂P/∂X_(k,m))(ζ-jet),

and define

  b_P(n)=Σ_(k,m)∈vars(P)
          a_(k,m)(-log(n+1))^m/(n+1)^(2k+3).

The sequence is in ℓ¹(N₀), by comparison of each finite summand
with a log-power times (n+1)^(-3).

Define

  H_P(z)=Σ_(n≥0) b_P(n)/(1-z/(n+1)^2).

The series converges normally on compact subsets of
C \ {1²,2²,3²,...}. At z=N², the n=N-1 summand has residue

  Res_(z=N²) H_P(z) = -N² b_P(N-1).

The remaining summands are holomorphic near N². Consequently,

  H_P is identically zero on the pole complement
    iff b_P(n)=0 for every n.

The forward direction follows by vanishing of every residue. The
reverse direction is immediate. Thus H_P is a faithful meromorphic
encoding of the gradient coefficient sequence.

## 2. FDSN arithmetic obstruction

Assume P is a minimal nonzero polynomial relation at the odd-zeta jet.
In characteristic zero, at least one evaluated partial derivative is
nonzero. Thus the finite vector (a_(k,m)) is nonzero.

For the family

  q_(k,m)(r)=(-log r)^m/r^(2k+3), r≥1,

finite prime-coordinate separation gives

  Σ_(k,m) a_(k,m) q_(k,m)(p) != 0

for some prime p. Since

  b_P(p-1)=Σ_(k,m) a_(k,m)q_(k,m)(p),

we obtain b_P(p-1) != 0 and hence H_P is not identically zero.

The separation proof is elementary: choose the smallest k with a
nonzero coefficient, and then the largest m at that k. Multiply by
p^(2k+3); the leading nonzero polynomial in log p cannot be cancelled
by the higher-k tail O((log p)^M/p²) along unbounded primes.

FDSN entrypoints:
- package: Irrationality-operator;
- Lake library: FdsnArithmetics;
- import: FDSN_ARITHMETICS.main;
- generic declarations: FDSN_ARITHMETICS_PRIME_DERIVATION,
  FDSN_ARITHMETICS_PRIME_CRITERION.

The concrete q-family must be explicitly specialized to the generic
criterion if that theorem is invoked. The existing FDSP2 theorem for
twistedRow is not silently identified with q_(k,m). Direct finite
prime separation already proves the coefficient-witness statement.

## 3. The exact analytic receiver

The minimal analytic statement sufficient for OZDI is

  P_RELATION_FUNCTIONAL_ZERO:
    ∀ P, Relation(P) -> H_P ≡ 0.

A weaker sufficient statement is

  P_RELATION_BOUNDARY_BOUNDED:
    ∀ P, Relation(P), ∀ N≥1,
      H_P(N²+i y)=O_(P,N)(1) as y↓0.

Indeed,

  lim_(y↓0) y H_P(N²+i y)=i N² b_P(N-1).

Local boundedness makes the left side zero, so all b_P(n)=0.
This contradicts the FDSN nonzero-prime witness.

The functional-zero condition is equivalent in strength to OZDI when
combined with the minimal-relation and coefficient-separation lemmas.
It is a receiver theorem to be derived, not a permitted custom CX.

## 4. Dedekind RH entrypoint and the precise point of contact

The opt-in literature-CX formal entrypoint is:

  package: The_end_of_rh
  library: DedekindRHResearch
  import: DedekindRHResearch
  declaration:
    TheEndOfRH.ResearchAxioms.RE_DEDEKIND_RH :
      TheEndOfRH.ALL_FIELD_DEDEKIND_RH.

This is an admitted research axiom for literal all-number-field
Dedekind RH. Its source-bound native work pass establishes compilation
of the axiom-relative root only; it does not prove the conjecture.
The research downward branch supplies classical RH after the existing
cyclotomic factorization provider RHAX06.

There are two possible entrypoints from this CX:

A. K=Q / prime-power explicit formula:
   use classical RH consequences to estimate von Mangoldt sums and
   tails in the prime-power expansion of the zeta derivatives.

B. Completed Dedekind zeta / real-zero geometry:
   use the critical-line zero statement to obtain a real-zero entire
   function after completion and reparameterization, then investigate
   whether a Hermite-Biehler or de Branges theorem applies.

Neither currently implies P_RELATION_FUNCTIONAL_ZERO or
P_RELATION_BOUNDARY_BOUNDED. In particular, RH zero locations do not
remove the artificial poles at N² whose residues are b_P(N-1).

## 5. The correct combined target

Do not ask Dedekind RH to imply OZDI directly. The required new
intermediate theorem is an explicit analytic adapter:

  RE_DEDEKIND_RH
    -> DEDekind_RH_P_FUNCTIONAL_ADAPTER
    -> P_RELATION_BOUNDARY_BOUNDED
    -> coefficient annihilation
    -> contradiction with FDSN prime witness
    -> OZDI.

The adapter must be a proved theorem, not an axiom. It must state
which completed Dedekind zeta or prime-power estimate controls H_P,
and it must retain dependence on P, its finite support, and its
gradient coefficients.

## 6. Dual Hermite-Biehler route: exact limitation

The historical candidate defines

  S(z)=sin(π√z)/(π√z),
  T_P(z)=S(z)H_P(z),
  E_±(z)=S(z)±iT_P(z).

If both E_+ and E_- satisfy the appropriate weak reflection modulus
inequalities, and S and H_P are reflection-real with S nonzero in
the upper half-plane, the inequalities imply

  |1+iH_P(z)|=|1-iH_P(z)|,
  Im H_P(z)=0.

Holomorphicity then forces H_P constant; its square-pole residues
force b_P=0.

However, the pair of weak-HB inequalities is itself P-dependent and
ranges over every numerical relation. It is not a standard
Dedekind-RH conclusion. It can only be used after deriving it from
the completed-zeta theory through an explicit adapter.

Also, the Herglotz property of H_P is equivalent (for real ℓ¹
coefficients) to a one-sign condition on b_P. General polynomial
gradients need not have one-sign coefficients.

## 7. Immediate reduced work plan

1. Keep the existing P-functional as the sole receiver; do not create
   a second functional in FDSN_OZDI_TRANSFER.
2. Finish the explicit FDSN q-family specialization or retain the
   direct prime-asymptotic separation proof.
3. For Dedekind RH, test the completed-zeta/Hermite-Biehler adapter
   only after writing the exact entire function and checking its
   zeros, real symmetry, and interlacing conditions.
4. In parallel, test whether the K=Q explicit formula yields a
   P-dependent estimate strong enough to control the resolvent
   boundary. An upper bound for a prime-counting error alone is not
   enough; it must imply the required boundedness at every N².
5. Keep the conditional theorem explicit:
   Dedekind RH + proved adapter -> OZDI.
   No such adapter is currently established.

No cross-package Lake dependency or Lean import is added here.
The two source packages retain their separate toolchains/dependency
roots until a concrete shared-target plan is approved.
