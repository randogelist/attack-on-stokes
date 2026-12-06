# Exact finite construction of the zeta-seven polynomial

Branch: main  
Target: B-Tier  
Evidence: paper proof and prepared source; native results are recorded separately.

## 1. Objects and scope

Fix a natural matrix size h, pairwise distinct positive integers j_1,...,j_h,
and W in Q[t]. Write z_j=-j_j^2 and D(t)=product_j(t-z_j). Distinct positive
poles give distinct z_j, so D'(z_j) is nonzero. Empty products and the
zero-dimensional determinant have their usual value 1.

The project moment conventions are

\[
m_n=(-1)^n B_{2n+2}\frac{(2n+7)!}{720(2n+2)!}
=\frac{(-1)^n}{6}\binom{2n+7}{5}B_{2n+2},
\]

\[
\mu_X((t+j^2)^{-1})
=j^6(X-H_j^{(7)})+\frac1{2j}-\frac16,
\qquad H_j^{(7)}=\sum_{v=1}^j v^{-7}.
\]

For P in Q[t], put mu_poly(P)=sum_n [t^n]P m_n. Define mu_X on
polynomial-plus-simple-pole decompositions by linearity. This is initially
an algebraic functional. Its identification with the positive real integral
at zeta(7) is a separate analytic identity.

The finite constructors in AffineMomentDeterminant.lean implement exactly
these rational formulas. They are defined on all inputs; PoleHypotheses
records positivity and injectivity for the intended rational-function
interpretation. The prepared Lean source proves degree, coefficient and
evaluation identities for the constructed matrix. Independent edges E07
and E08 now supply the exact Lagrange and residue-Vandermonde identities;
bridges B07 and B08 identify them with this construction. These source
proofs have not been promoted to native work passes or final certification.

## 2. The finite partial-fraction identity

For n>=0 let S_n(t)=W(t)t^n. Perform monic division:

\[
S_n(t)=D(t)U_n(t)+R_n(t),\qquad \deg R_n<h.
\]

If h=0, D=1 and R_n=0. For h>0, evaluating at a node gives
R_n(z_j)=S_n(z_j). Define

\[
r_{n,j}=\frac{S_n(z_j)}{D'(z_j)}.
\]

Then the polynomial

\[
T_n(t)=\sum_j r_{n,j}\frac{D(t)}{t-z_j}
\]

has degree at most h-1 and agrees with R_n at every z_j. At z_j, the jth
term is r_{n,j}D'(z_j)=S_n(z_j); every other term vanishes. A polynomial
of degree less than h cannot have h distinct roots unless it is zero.
Thus T_n=R_n and

\[
\boxed{\frac{W(t)t^n}{D(t)}
=U_n(t)+\sum_j\frac{r_{n,j}}{t+j_j^2}.}
\]

This proves that the following affine coefficient formulas are the actual
algebraic moments, not free coefficients selected to fit the target:

\[
a_n=\mu_{\rm poly}(U_n)
+\sum_jr_{n,j}\left(
-j_j^6H_{j_j}^{(7)}+\frac1{2j_j}-\frac16\right),
\qquad
b_n=\sum_jr_{n,j}j_j^6.
\]

In particular mu_X(Wt^n/D)=a_n+b_nX.

`LagrangeRemainder.eq_divByMonic_mul_add_sum` proves the generic cleared
identity from monic division and interpolation. The bridge
`PartialFractionBridge.cleared_partial_fraction_identity` identifies its
nodes, node polynomial, cofactor denominators and residues with the
constructor's exact definitions. Its `partial_fraction_eval` endpoint
also proves the rational pointwise formula, assuming explicitly that
every denominator at the evaluation point is nonzero. The bridge does
not assume a partial-fraction decomposition.

## 3. The explicit rational determinant

Set A_(i,l)=a_(i+l), B_(i,l)=b_(i+l), with 0<=i,l<h, and define

\[
\Delta(X)=\det(A+XB)\in\mathbb Q[X].
\]

Every entry has degree at most one. The determinant expansion therefore
gives degree Delta<=h. Its constant coefficient is det A and its coefficient
of X^h is det B. Evaluation at any real x commutes with the finite
determinant:

\[
\Delta(x)=\det\bigl((a_{i+l}+xb_{i+l})_{i,l}\bigr).
\]

These are the unconditional finite identities supplied by the prepared E06
source. No family Q_k is assumed in their construction.

## 4. The actual leading coefficient

Put V_(i,j)=z_j^i and

\[
w_j=\frac{j_j^6 W(z_j)}{D'(z_j)}.
\]

Since r_(i+l,j)=W(z_j)z_j^(i+l)/D'(z_j), direct multiplication gives

\[
B=V\operatorname{diag}(w_j)V^{\mathsf T}.
\]

Consequently

\[
\det B=(\det V)^2\prod_jw_j.
\]

The distinct-node Vandermonde identity gives
det V=product_(i<j)(z_j-z_i), and pairing the two oriented differences yields

\[
\prod_jD'(z_j)
=(-1)^{h(h-1)/2}(\det V)^2.
\]

Thus

\[
\boxed{\det B=(-1)^{h(h-1)/2}
\prod_j j_j^6W(-j_j^2).}
\]

If every W(-j_j^2) is nonzero, the top coefficient is nonzero, so
degree Delta=h and the same expression is its leading coefficient.
For the retained numerator

\[
W(t)=\prod_{a\in A}(t+a^2)^r,
\]

with even r and every a<j_j, all W(-j_j^2) are positive. Therefore

\[
|\operatorname{lc}\Delta|
=\prod_jj_j^6\prod_{a,j}(j_j^2-a^2)^r.
\]

This is the project's existing leading-magnitude formula with its sign
and finite hypotheses made explicit. The prepared E08 source proves the
weighted-Hankel factorization and the complete signed cancellation.
`LeadingCoefficientBridge.slopeMatrix_eq_residueWeightedHankel` connects
that edge to E06, and `momentDeterminant_leadingCoeff_product` derives the
actual leading coefficient. The bridge proves slope nonsingularity from
pole positivity and numerator nonvanishing rather than receiving it as
an assumption. For the prescribed weight polynomial, finite separation
of its natural roots and the poles proves the required nonvanishing.
The source also gives its complete absolute leading-coefficient product,
with absolute differences, for arbitrary natural multiplicity.

The finite identities include h=0. In that case the determinant and
empty products are one, and its natural degree is zero. Native execution
and certification remain separate evidence gates for every module.

## 5. Canonical coefficient-denominator normalization

For an arbitrary F in Q[X], define

\[
d(F)=\operatorname{lcm}\{
\operatorname{den}([X^i]F):i\in\operatorname{supp}F\}.
\]

The empty least common multiple is 1. Every rational denominator is a
positive natural number, so d(F)>0. Define P_F coefficientwise by

\[
[X^i]P_F=d(F)[X^i]F.
\]

Each coefficient is an integer because its reduced denominator divides
d(F). Thus P_F belongs to Z[X], and its image in Q[X] is exactly d(F)F.
In particular,

\[
\deg P_F\le\deg F,\qquad P_F(x)=d(F)F(x).
\]

The multiplier is least in the divisibility sense. If a positive integer n
has nF in Z[X], write a coefficient of F in lowest terms a/b. Since b
divides na and gcd(a,b)=1, b divides n. Every coefficient denominator
therefore divides n, so d(F) divides n.

CanonicalNormalization.lean implements this construction using the
coefficient-denominator LCM. It does not replace that LCM with an uncontrolled
product of entry denominators.

For Delta nonzero, set

\[
F=\frac{\Delta}{|\operatorname{lc}\Delta|},\qquad
Q=P_F,\qquad L=d(F).
\]

The leading coefficient of F is +1 or -1. Therefore lc Q=+L or -L.
Also Q is primitive. Indeed, if an integer g>1 divided every coefficient
of Q, it would divide L, and (L/g)F=Q/g would be integral. This contradicts
the least-multiplier property. Equivalently, if one first clears Delta by
any positive rational-coefficient denominator, dividing the resulting
integer polynomial by the positive gcd of its coefficients yields the
same Q with the sign determined by Delta.

This construction preserves the original arithmetic normalization exactly.

## 6. Preserve the small/large-prime split

The square-budget receiver concerns L_small, not the full L. Write the
exact finite factorization

\[
L=L_{\rm large}L_{\rm small},
\qquad
f=F(x)L_{\rm large}.
\]

Then the constructed integer polynomial obeys

\[
\boxed{Q(x)=fL_{\rm small}.}
\]

Applying the square budget to the full L instead would impose a different
and much stronger arithmetic condition. The new connections must therefore
carry the finite equality L=L_large L_small explicitly.

When Delta(x)>0, positive leading-magnitude normalization gives F(x)>0.
For positive L_large, f>0. The earlier finite and cofinal receivers now
consume this constructed Q, its proved degree bound, and this exact value
identity. Their analytic and cofinal budget hypotheses remain separate.

## 7. What this closes and what remains

The finite algebra constructs the rational moment determinant, identifies
its coefficients, and produces its canonical integer normalization.
The prepared Lean edges and bridges provide full proof bodies for the
constructor's finite determinant identities, exact partial fractions,
Vandermonde leading coefficient, and denominator-clearing construction.

The following do not follow from these algebraic identities alone:

- identification with the positive integral for the actual zeta value;
- the analytic logarithmic estimate for F times L_large;
- a cofinal small-prime square budget;
- any native compiler pass or theorem certification.

The source graph can therefore remove an assumed arbitrary integer-polynomial
family from the receiver interface. It cannot manufacture the remaining
cofinal arithmetic estimate.

## Sources

The moment definitions and retained selector are from
[ZETA7_PADIC_HARMONIC_BLOCK_SEPARATION.txt](https://github.com/randogelist/attack-on-stokes/blob/b99a5609705b29ed1a51ceeec735892ad420c31e/Irrationality-snipa/ZETA7_PADIC_HARMONIC_BLOCK_SEPARATION.txt)
and the concrete arithmetic analysis in
[ZETA7_COFINALITY_ARITHMETIC_ATTEMPT_20261206.md](https://github.com/randogelist/attack-on-stokes/blob/b99a5609705b29ed1a51ceeec735892ad420c31e/Irrationality-snipa/ZETA7_COFINALITY_ARITHMETIC_ATTEMPT_20261206.md).

The degree and coefficient APIs are in pinned
[Mathlib/LinearAlgebra/Matrix/Polynomial.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/LinearAlgebra/Matrix/Polynomial.lean).

The interpolation and finite-product inputs are in pinned
[Lagrange.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/LinearAlgebra/Lagrange.lean),
[Vandermonde.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/LinearAlgebra/Vandermonde.lean),
and [LocallyFinite.lean](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Algebra/Order/BigOperators/Group/LocallyFinite.lean).

[Signed atomic positivity](SIGNED_ATOMIC_POSITIVITY.md) develops the
resulting finite Gram-pencil structure and the separate fixed-family
all-orders positivity theorem on paper. Its analytic conclusions are
not native Lean results from the finite algebra modules.

All new derivations here are symbolic. No assistant-local Lean, Lake, kernel,
numerical pilot, explicit hashing, or CI state polling was used.

