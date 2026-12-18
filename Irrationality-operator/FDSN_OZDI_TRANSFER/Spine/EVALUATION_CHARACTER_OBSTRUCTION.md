# Evaluation character obstruction and the missing FDSN–OZDI rigidity

Target: FDSN_OZDI_TRANSFER.  
Status: B-Tier structural audit; supports the sole WX T4.  
CX_01: excluded.

## 1. The evaluation character is well-defined

For k,m >= 0 define

  a_(k,m)(n) = (-log n)^m / n^(2*k+3).

Each generator belongs to ℓ¹(N), since

  sum_n (log n)^m / n^(2*k+3) < infinity.

The ℓ¹ arithmetic functions form a commutative Banach algebra under
Dirichlet convolution, with

  ||f*g||₁ <= ||f||₁ ||g||₁.

For f in this algebra define

  χ₀(f) = sum_(n>=1) f(n).

Absolute convergence and the Cauchy product give

  χ₀(f*g) = χ₀(f) χ₀(g).

Thus χ₀ is a unital algebra character on the convolution Banach algebra,
and in particular on the Q-subalgebra

  A_FDSN = Q[a_(k,m) : k,m >= 0].

Termwise differentiation of the absolutely convergent zeta Dirichlet
series gives

  χ₀(a_(k,m)) = ζ^(m)(2*k+3).

Therefore OZDI is equivalent to injectivity of χ₀ restricted to
A_FDSN, in the sense that no nonzero polynomial in finitely many
generators belongs to its kernel.

This equivalence identifies the problem; it does not prove injectivity.

## 2. Prime-coordinate independence does not imply character injectivity

FDSN_ARITHMETICS proves algebraic independence of the generators as
elements of the convolution algebra, using their prime-coordinate
vectors. This means the abstract homomorphism

  Q[X_(k,m)] -> A_FDSN,
  X_(k,m) |-> a_(k,m)

has zero kernel.

OZDI asks whether the composition

  Q[X_(k,m)] -> A_FDSN -> C
                         χ₀

also has zero kernel.

Injectivity of the first map does not imply injectivity of the second.
The second map is a particular character and may have a nontrivial
kernel even when its domain is a polynomial algebra.

A simple model demonstrates the logical obstruction. In a polynomial
algebra Q[X,Y], the evaluation character X↦1, Y↦1 has kernel containing
X-Y, although X and Y are algebraically independent as elements of
Q[X,Y]. The arithmetic character χ₀ is more structured, but FDSN
algebraic independence alone does not establish that its kernel is zero.

## 3. Exact interaction with the prime derivations

Recall

  E_p(f)(n) = v_p(n) f(n),

and the shifted prime derivation

  D_p(f)(n) = (1+v_p(n)) f(pn).

Then

  χ₀(D_p f)
    = sum_n (1+v_p(n)) f(pn)
    = sum_(m:p|m) v_p(m) f(m)
    = χ₀(E_p f).

This identity is exact for absolutely summable f for which the displayed
weighted sums converge; it holds in particular on finitely supported
functions.

It does **not** give a derivation on the scalar image of χ₀. In general
χ₀(D_p f) is not determined by χ₀(f).

Concrete witness: let f = δ_p - δ_1. Then

  χ₀(f) = 0,

but

  χ₀(D_p f) = χ₀(E_p f) = 1.

Thus D_p does not preserve ker χ₀ and cannot descend to a well-defined
derivation on the quotient by ker χ₀. This blocks the tempting argument
that the prime derivations automatically act on the numerical
odd-zeta values after evaluation.

This is not a counterexample to OZDI. It is a counterexample to that
proposed derivation-descent mechanism.

## 4. What a valid transfer must add

To prove OZDI from FDSN_ARITHMETICS, one needs an additional theorem
specific to the arithmetic generators and the character χ₀. Possible
forms include:

A. **Character-kernel rigidity.** Prove directly that if
P(a_(k,m)) is a nonzero element of A_FDSN, then
χ₀(P(a_(k,m))) != 0. This is exactly OZDI in algebraic packaging, so it
is an endpoint statement, not an acceptable unexplained intermediate
lemma.

B. **A stronger structural criterion.** Find a condition on an element
of A_FDSN, verifiable from its prime-coordinate/Dirichlet coefficients,
which guarantees its χ₀-value is nonzero, and prove every nonzero
polynomial in the generators satisfies that condition.

C. **A family of characters plus rigidity.** Construct characters
χ_t on a common algebra that contain χ₀ as a limit or boundary value,
and prove that a polynomial relation at χ₀ forces a contradiction using
uniform estimates, sign/positivity, monotonicity, or a boundary
singularity theorem. Mere nonvanishing for generic t is insufficient:
the relation is only known at t=0.

D. **A differential deformation theorem.** Construct a derivation or
deformation on the generated algebra that is compatible with χ_t and
whose boundary behavior forces a zero at t=0 to have all coefficient
witnesses zero. The δ_p−δ_1 calculation shows this cannot simply be
the existing D_p descending through χ₀.

Any such route must be proved without assuming injectivity of χ₀, OZDI,
or CX_01.

## 5. Relation to the previous boundary-functional route

The previous OZDI candidate formed

  b_P(n) = sum_i (∂_i P)(χ₀(a_i)) a_i(n)

and a resolvent-type functional

  H_P(z) = sum_n b_P(n)/(1-z/(n+1)^2).

The prime-vector argument can show b_P is nonzero when the evaluated
gradient is nonzero. It cannot show that the numerical relation
P(χ₀(a_i))=0 forces H_P to satisfy the required boundary rigidity.

That implication was previously supplied by the excluded CX_01
admission bridge. It must now be derived from an independent analytic
property of the FDSN-generated family. No such property has yet been
identified in the current proof.

Also, the minimal-relation argument must be handled carefully for the
infinite family: a relation has finite support, but minimal total degree
alone gives a nonzero evaluated gradient only after proving that a
nonconstant polynomial relation cannot have all its partial derivatives
evaluate to zero. This follows in characteristic zero from minimality:
a nonzero partial derivative has smaller degree and would itself be a
relation if its evaluation vanished.

## 6. Current mathematical conclusion

Established structurally:

1. χ₀ is a well-defined algebra character on the ℓ¹ convolution algebra
   containing the generators.
2. Its values on the generators are the odd-zeta derivatives.
3. FDSN prime-coordinate independence proves abstract algebraic
   independence before applying χ₀.
4. The existing prime derivations do not descend through χ₀ in general.
5. The kernel of χ₀ on the generated algebra is the exact remaining
   numerical OZDI obstruction.

Not established:

- ker(χ₀|A_FDSN) = 0;
- a boundary-analytic theorem deriving this kernel triviality;
- a CX_01-free OZDI proof.

## 7. Next test

Do not add another generic derivation wrapper. The next productive test is
to identify a coefficient invariant of nonzero polynomials in the
a_(k,m) that is preserved or detected by χ₀ and is forced to be nonzero.
Candidates to examine include the first nonzero Dirichlet coefficient,
prime-power filtration, multiplicative support, and asymptotic behavior
of partial sums.

A candidate invariant is useful only if it survives polynomial
convolution and proves nonvanishing of the total coefficient sum.

This remains the sole singular WX: evaluation-character faithfulness.
