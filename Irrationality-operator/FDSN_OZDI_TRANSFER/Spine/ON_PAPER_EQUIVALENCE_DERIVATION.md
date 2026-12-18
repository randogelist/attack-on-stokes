# On-paper derivation: OZDI and P-functional annihilation

Target: FDSN_OZDI_TRANSFER.
Mode: B-Tier.
Status: conditional structural theorem; no Lean verification.
The Dual Hermite-Biehler route is excluded.

## 1. Statement

Let J=ℕ×ℕ and x_(k,m)=ζ^(m)(2k+3). Let
R=ℚ[X_j:j∈J] be the polynomial ring in countably many variables,
with each polynomial having finite support. Define

  ev : R →ₐ[ℚ] ℂ
  ev(X_(k,m))=x_(k,m).

Let Relation(P) mean ev(P)=0. For every P define

  a_(k,m)(P)=ev(∂P/∂X_(k,m)),
  b_P(n)=Σ_(k,m)∈P.vars
       a_(k,m)(P)(-log(n+1))^m/(n+1)^(2k+3),

and

  H_P(z)=Σ_(n≥0)b_P(n)/(1-z/(n+1)^2).

Define

  PFA := ∀P, Relation(P) -> ∀z, H_P(z)=0.

The structural theorem is

  OZDI ↔ PFA,

subject to the finite-support, summability, and P-functional
boundary-recovery lemmas detailed below. No RH premise is used.

## 2. Forward direction

Assume OZDI, so ev is injective. Let Relation(P). Then

  ev(P)=0=ev(0),

hence P=0. Every formal partial derivative is zero, so
a_(k,m)(P)=0 for all indices. Consequently b_P(n)=0 for all n,
and H_P(z)=0 for every z. Thus OZDI -> PFA.

This direction is already represented by
CX01OZDI.annihilation_of_ozdi in
BKQRH_OZI/CX_01_OZDI/Spine/R05_FunctionalAnnihilation.lean.

## 3. Reverse direction

Assume PFA and suppose OZDI fails. Then ev is not injective, so
there exists a nonzero polynomial relation. Since total degree is
well-founded, choose a nonzero relation P of minimal total degree.

### 3.1 Nonzero evaluated gradient

A nonzero constant cannot be a relation. Hence P is nonconstant.
In characteristic zero, some formal partial derivative
∂P/∂X_i is nonzero. If every evaluated partial derivative were
zero, that derivative would be a nonzero relation of strictly
smaller total degree. This contradicts minimality.

Therefore

  ∃i, a_i(P) ≠ 0.

The source-level proof is assembled from:
- partial_coefficient_derived;
- strict_partial_degree_derived;
- polynomial_descent_of_partial_facts;
- minimal_relation_of_descent.

### 3.2 Nonzero coefficient

The finite coefficient-separation lemma gives

  (∃i, a_i(P)≠0) -> ∃N, b_P(N)≠0.

For the concrete q_(k,m) rows, choose the least first index k₀
with a nonzero coefficient and the greatest m₀ at k₀. Normalize
the finite sum at x=N+1 by multiplying by
x^(2k₀+3)/(log x)^m₀. The leading term has fixed nonzero magnitude;
lower m terms at k₀ decay as inverse powers of log x, and higher k
terms decay at least as x^-2 times a fixed logarithmic polynomial.
Choose x sufficiently large. The leading term dominates the finite
tail, so the sum cannot vanish.

The current source proof separation_derived implements this
natural-index argument. It produces N∈ℕ, not necessarily a prime.
No prime restriction is needed because H_P has a pole at every
positive integer square.

### 3.3 Summability

There are finitely many gradient terms. For x≥1,

  (log x)^m ≤ m! x,

so

  |a_(k,m)| (log x)^m/x^(2k+3)
    ≤ |a_(k,m)| m!/x².

The shifted quadratic series converges. Therefore

  Σ_(N≥0)|b_P(N)|<∞.

The candidate source proof is summability_derived in
S02a_Summability.lean.

### 3.4 Boundary recovery

For any ℓ¹ sequence b and fixed N, define

  H(z)=Σ_(n≥0)b(n)/(1-z/(n+1)^2).

Isolating the n=N term gives

  lim_(y↓0)yH((N+1)^2+iy)
    = i(N+1)^2 b(N).

Indeed, the diagonal term equals the right-hand side exactly.
For n≠N, the square-gap estimate gives

  | y (n+1)^2 b(n) /
    ((n+1)^2-(N+1)^2-iy) |
    ≤ y(N+2)|b(n)|.

The sum of off-diagonal terms is bounded by
y(N+2)Σ_n|b(n)| and tends to zero.

Now PFA says H_P is identically zero for the relation P. Hence
the scaled boundary limit is zero, so b_P(N)=0 for every N.
This contradicts the nonzero coefficient from 3.2.

Therefore PFA -> OZDI.

## 4. Conclusion

  OZDI ↔ PFA.

This is the structural equivalence. The proof uses:
- polynomial minimality in characteristic zero;
- finite coefficient separation;
- coefficient ℓ¹ summability;
- the exact P-functional boundary limit.

The source-level candidate modules already contain these interfaces,
but the historical R48 checkpoint explicitly says the combined
equivalence is uncompiled. The paper derivation is not native evidence.

## 5. RH-conditional theorem

The minimal RH input matching the present functions is classical RH:

  CLASSICAL_RH := _root_.RiemannHypothesis.

The completed-zeta functional equation and Hadamard product are
unconditional. RH supplies the critical-line location of the
nontrivial zeros. The additional theorem needed is

  RH_TO_PFA : CLASSICAL_RH -> PFA.

Then Section 4 yields

  CLASSICAL_RH -> OZDI.

This is the single remaining mathematical WX. It must be a
relation-sensitive analytic theorem. It cannot be replaced by the
claim that RH gives an ordinary upper bound for prime sums: the
P-functional boundary estimate at a nonzero coefficient would
contradict the exact boundary limit and already prove the desired
noncancellation.

## 6. Do not conflate endpoints

The full FDSN_ARITHMETICS theorem concerns algebraic independence
of arithmetic functions in the Dirichlet-convolution algebra. It
does not by itself imply injectivity of the numerical evaluation
character ev at s=0.

The OZDI-specific coefficient-separation statement is a specialization
inside the P-functional proof. The current S02b source actually
proves a natural-index coefficient witness, which is sufficient and
simpler than forcing a prime-index specialization of the FDSP2
twistedRow theorem.

Thus the safe theorem architecture is:

  FDSN/FDSP2 arithmetic foundation
       + finite OZDI coefficient separation
       + P-functional recovery
       + [CLASSICAL_RH -> PFA]
       -> OZDI.

No theorem CLASSICAL_RH -> (full FDSN_ARITHMETICS ↔ OZDI) is claimed.
