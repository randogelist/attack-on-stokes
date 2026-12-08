# FRONTDOOR_DIRICHLET_L_INDEPENDENCE_PACKAGE

**Scope:** FRONTDOOR_SPECIALISATION_2 (T4)  
**Classification:** B-Tier theorem package; paper derivations, not native-verified  
**Working branch:** main  
**Parent:** NumberTheory.Frontdoor.frontdoor_native  
**Frozen target:** FRONTDOOR_DIRICHLET_L_LINEAR_INDEPENDENCE_TARGET K

This package refines the proof route in README.md without changing the
registered Lean target. In particular, prime-support separation is replaced
by separation on positive integers. Neither Dirichlet's theorem on primes in
arithmetic progressions nor any conjecture on L-values is required.

The AX_ names below designate proposed reusable theorem interfaces, not
Lean axiom declarations or existing certified supply.

## 1. Fixed semantics

Use precisely the zero-based Lean construction in ../Frontdoor/Definitions.lean.
For b >= 2 and 0 < sigma < 1 let

\[
q_j=b^{3^{j+1}}+1,\quad
w_j=\operatorname{weight}(b,\sigma,j),\quad
m_j=\operatorname{alphabet}(b,\sigma,j).
\]

The space D of admissible codes is the product of the finite alphabets
1,...,m_j. The inherited parameter map is

\[
X_b(c)=\frac{b^2-b+2}{q_0}+\sum_{j\ge0}\frac{c_j}{q_{j+1}}.
\]

For i=(chi,k), chi primitive of positive conductor, k>=1, put s_i=2k+1 and

\[
f_i(n)=\chi(n)n^{-s_i}\quad(n\ge1),\qquad
V_i(r)=L(s_i+2r,\chi)=\sum_{n\ge1}f_i(n)n^{-2r}.
\]

The constructed value is

\[
Y_i(c)=V_i(0)+\sum_{j\ge0}\frac{c_j}{q_{j+1}}V_i(j+1).
\]

The constant coordinate is indexed separately by Option DirichletLIndex:
Y_none=1, Y_some(i)=Y_i. All independence statements concern the indexed
family, so collisions cannot be discarded by taking a set of values.

Let K be any countable subfield of C, or a countable field with an algebra
map into C as in the existing Lean endpoint. The intended K_Dir is the
relative algebraic closure inside C of Q(L(n,chi): n>=2, chi primitive).
This field is countable: the character set is a countable union of finite
sets, the generated field consists of finite rational expressions in a
countable set, and there are countably many polynomials over it, each with
finitely many roots.

## 2. Arithmetic block

### AX_MULTIPLICATIVE_CHARACTER_LINEAR_INDEPENDENCE

This interface is discharged by the pinned Mathlib theorem
`linearIndependent_monoidHom` in
`Mathlib.LinearAlgebra.LinearIndependent.Basic`.

For a multiplicative monoid M and an integral domain F, Mathlib proves that
the family of all monoid homomorphisms M ->* F, viewed as functions M -> F,
is linearly independent over F. Restricting this family along an injective
indexing map preserves linear independence.

The specialization packages each concrete Dirichlet coefficient function
as a monoid homomorphism in AX02. AX01 then applies the Mathlib theorem to
that injective family. Thus AX01 is a proved library bridge, not a remaining
research hypothesis in the top-level closure.

### AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION

The map i -> f_i is injective on the actual primitive-character/odd-weight
index type.

Proof: if two functions agree, let Q be the product of their positive
conductors. Both characters take value 1 at n=1+Q>1. Equality there implies
s_i=s_l. Equality on all positive integers then implies equality of the
character values. Lift both characters to modulus Q. Their lifts agree on
units because every unit has a positive integer representative. By
conductor_changeLevel their conductors agree, since both were primitive.
Equality of the original characters at that modulus follows from positive
integer representatives (or injectivity of changeLevel). Proof fields do
not distinguish equal indices.

In particular, each f_i is unital and completely multiplicative on the
positive integers, and AX_MULTIPLICATIVE_CHARACTER_LINEAR_INDEPENDENCE gives

\[
g\ne0 \Longrightarrow
\exists N\ge1:\ a_g(N)\ne0,\qquad
a_g(n)=\sum_i g_i f_i(n)
\]

for every nonzero finitely supported complex coefficient vector g.

This is the replacement for WX_DIRICHLET_PRIME_SUPPORT_NONDEGENERACY.
It proves nonvanishing at some positive integer, which is exactly what
the downstream asymptotic requires. It does not assert nonvanishing on
primes, and no such stronger assertion is needed.

## 3. Analytic block

### AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT

For each nonzero finite vector g, set

\[
A_g(r)=\sum_i g_i V_i(r),\qquad
N=\min\{n\ge1:a_g(n)\ne0\},\qquad
B=\zeta(3)\sum_i|g_i|.
\]

The sums converge absolutely, and

\[
\boxed{
\left|N^{2r}A_g(r)-a_g(N)\right|
\le B\left(\frac{N}{N+1}\right)^{2r}
\quad(r\ge0).
}
\]

Proof: |f_i(n)|<=n^-3, so sum |a_g(n)|<=B. Expand the finite linear
combination of absolutely convergent L-series, discard the zero coefficients
below N, and bound (N/n)^{2r} for n>N by (N/(N+1))^{2r}.

Consequently, eventually in r,

\[
|A_g(r)|\ge \frac{|a_g(N)|}{2}N^{-2r}.
\]

This gives a quantitative nondegeneracy theorem without any limiting
distribution of primes.

### AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY

For every admitted b,sigma,c,i, the actual deformed series is absolutely
summable:

\[
\sum_{j\ge0}\left|\frac{c_j}{q_{j+1}}V_i(j+1)\right|
\le\zeta(3)\sum_{j\ge0}\frac{c_j}{q_{j+1}}<\infty.
\]

Proof: |V_i(r)|<=zeta(3) for all r>=0 by termwise norm comparison. The
existing FRONTDOOR variable_series_summable theorem supplies the outer
summability. This discharges the intended hsummable input of the endpoint.

### AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE

For every fixed integer N>=1,

\[
\boxed{\lim_{j\to\infty}\frac{N^{2(j+1)}}{w_{j+1}}=0.}
\]

Proof: eventual_weight_eq_ceil gives w_n>=q_n^eta with
eta=2(1-sigma)/(1+2sigma)>0. Since log q_n >= 3^{n+1} log b, the difference
eta*log(q_{j+1})-2(j+1)*log N tends to positive infinity.

The actual parent lemma variableTail_bounds also gives, by taking the
maximal admissible digit code m,

\[
\sum_{n>j}\frac{m_n}{q_{n+1}}
\le\frac{2}{q_{j+1}w_{j+1}}.
\]

This uses the zero-based tail starting at j+1. It is not a new assumption
about an abstract lacunary sequence.

## 4. Bridge and assembly block

### AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS

For every nonzero finite complex vector g (on the nonconstant indices) and
every beta in C, the affine fiber

\[
E_{g,\beta}=\{c\in D:\ \sum_i g_iY_i(c)=\beta\}
\]

is finite.

In fact there exists J=J(b,sigma,g) such that, if distinct codes c,c' first
differ at digit j>=J, then

\[
\boxed{
\left|\sum_i g_i(Y_i(c')-Y_i(c))\right|
\ge\frac{|a_g(N)|}{4q_{j+1}N^{2(j+1)}}>0.
}
\]

Proof: the difference equals

\[
\frac{c'_j-c_j}{q_{j+1}}A_g(j+1)+R_j,\qquad
|R_j|\le\frac{2B}{q_{j+1}w_{j+1}}.
\]

The remainder bound uses |c'_n-c_n|<=m_n and |A_g(n+1)|<=B. The nonzero
integer digit difference has modulus at least one. Choose J sufficiently
large for the leading-coefficient lower bound and
2B*N^{2(j+1)}/w_{j+1}<=|a_g(N)|/4. The reverse triangle inequality gives
the displayed lower bound. Thus projection to the first J digits is
injective on each affine fiber, and

\[
\boxed{\#E_{g,\beta}\le\prod_{j=0}^{J-1}m_j.}
\]

The bound does not depend on beta. For a finite relation on the full Option
index, the constant-only case has an empty zero fiber unless the coefficient
vector is zero. Otherwise use this affine fiber theorem after applying
the injective scalar embedding K -> C. This discharges hfinite of the
existing Lean endpoint.

### AX_COUNTABLE_RELATION_EXCLUSION

For each countable K, the nonzero finitely supported vectors on
Option DirichletLIndex form a countable set. A countable union of their
finite zero fibers is countable. Remove precisely this union.

\[
G_{b,\sigma,K}=
D\setminus\bigcup_{0\ne g\in K^{(I\sqcup\{*\})}}
\{c:\textstyle\sum_i g_iY_i(c)=0\}.
\]

For every c in G the indexed family Y is linearly independent over K.
The prepared theorem exists_coCountable_codes_of_finite_relation_fibers
already implements this abstract assembly; native verification is pending.

### FRONTDOOR_DIRICHLET_L_LINEAR_INDEPENDENCE

The root target, without external research premises, is

~~~lean
theorem FRONTDOOR_DIRICHLET_L_LINEAR_INDEPENDENCE_native
    (K : Type*) [Field K] [Algebra K ℂ] [Countable K] :
    FRONTDOOR_DIRICHLET_L_LINEAR_INDEPENDENCE_TARGET K
~~~

This is a proposed final signature, not a declaration added in this batch.
Use the existing conditional endpoint with proved summability and finite
fibers. The good set may depend on K; no single good set is claimed to
work for all countable subfields simultaneously.

## 5. Geometric corollary (separate output)

Let H=H(b,sigma) be the actual FRONTDOOR image. Remove from H the image of
the countable bad code set, obtaining X. Every code of a member of X is good,
even without invoking uniqueness. The exceptional image is countable.
Since sigma>0, its critical Hausdorff measure is zero. The parent theorem
gives

\[
0<\mathcal H^\sigma(X)=\mathcal H^\sigma(H)<\infty,
\qquad \dim_H X=\sigma.
\]

The image theorem is a corollary to the frozen code-level Lean target, not
silently included in its current declaration. The algebraically closed
countable field K_Dir gives transcendence of each Y_i over K_Dir (and in
particular over Q), but the package asserts only simultaneous linear
independence, not joint algebraic independence or irrationality of the
undeformed L-values.

## 6. Dependency and work register

| Proposed interface | Mathematical route | Evidence |
| --- | --- | --- |
| AX_MULTIPLICATIVE_CHARACTER_LINEAR_INDEPENDENCE | Mathlib `linearIndependent_monoidHom` plus injective reindexing | Proved library bridge in prepared Lean source |
| AX_PRIMITIVE_DIRICHLET_COEFFICIENT_SEPARATION | Common modulus, conductor invariance | Paper derivation |
| AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT | Absolutely summable Dirichlet coefficients | Paper derivation |
| AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY | Parent variable series + uniform L-bound | Paper derivation |
| AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE | Parent weight clipping + tail | Paper derivation |
| AX_FRONTDOOR_DIRICHLET_FINITE_RELATION_FIBERS | Quantitative first-digit domination | Paper derivation |
| AX_COUNTABLE_RELATION_EXCLUSION | Countable union of finite fibers | Generic proved bridge in prepared Lean source; not an AX input |
| Root | Assemble AX02–AX06, proved AX01, and the countability bridge | Pending native verification |

Three work blocks: M1 concrete coefficient separation and leading coefficient;
M2 summability and digit domination; M3 exact finite relation fibers and
native root assembly. AX06 is the central remaining theorem. AX01 and the
countability bridge are derived from existing Mathlib/generic Lean results. No new global axioms or proof placeholders
are introduced by this specification.

The native foundation source directory is
LeanCutout/NativeMathlib/MMSMFoundation, selected by
LeanCutout/NativeMathlib/Mathlib433/lakefile.toml. The DirichletCharacter
Basic/Orthogonality, LSeries Dirichlet, Finsupp Encodable, Set Countable,
LinearIndependent Defs and HausdorffDimension modules were located there
by static source inspection. In particular, conductor_changeLevel,
changeLevel_eq_cast_of_dvd, LSeriesSummable_of_one_lt_re and countable_iUnion
are present. Complete elaboration and transitive proof checks remain pending.

Lean v4.33.0; Mathlib db584cd6d46c92f209a44c0f1c829460d327499d.
Provider pin 286f544daf68c3dbb0aba5f3493f105d92157d78, unchanged.
Inspected source 7cbf088b23e11eb08915e26a3d3cec5fafac0cf5.
No Lean, Lake, kernel audit, explicit hashing, worker assignment, scheduler
submission, CI polling or evidence promotion. Parent certification and
broader project goal unchanged.
