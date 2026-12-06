# The p-adic spectral content frontier for the actual zeta-seven determinant

Branch: main  
Target: B-Tier  
Date: 2026-12-06  
Evidence: paper derivations; native evidence is unchanged.

The arithmetic source inputs were published and read back exactly before
this connecting note: the filter-content result at revision
a560431ebb126f793d98d97e42904cbf6ea8274b, and the Bernoulli-jet result
and clarified moving-cost note at revision
d3131d379be7db444c989df611cfc4b701810b81.

This continuation identifies the exact denominator cost as the negative
valuation mass of the actual determinant's p-adic roots. It gives a finite
matrix-factor certificate for upper bounds on that mass and combines the
AHVR evaluation of the remaining raw leading cost into one normalized
content-recovery frontier. The content bound that would make the frontier
strictly negative is not established.

## 1. The actual normalized pencil

Retain the selector, rational moment functional, and determinant from
[CONTENT_RECOVERY_RATE.md][content]. Write

\[
D(t)=\prod_{j\in J_K}(t+j^2),\qquad
l_j(t)=D(t)/(t+j^2),\qquad
z_j=-j^2,
\]

\[
\mathcal B_K(X)_{j,k}
=\mu_X\!\left(\frac{W(t)l_j(t)l_k(t)}{D(t)}\right),
\qquad d_j=j^6W(z_j)D'(z_j)\ne0.
\]

The exact pole-basis identity in [the harmonic-block note][harmonic] is

\[
\operatorname{diag}(d_j^{-1})\mathcal B_K(X)
=XI-\operatorname{diag}(H_j^{(7)})+\mathcal E_K
=XI-T_K,
\tag{S1}
\]

where \(T_K=\operatorname{diag}(H_j^{(7)})-\mathcal E_K\) is a
fully specified rational matrix. The off-diagonal entries of
\(\mathcal E_K\) are the polynomial moments divided by \(d_j\);
the diagonal also contains \(1/(2j^7)-1/(6j^6)\).
The harmonic terms have not been removed.

Both sides have the same monic determinant:

\[
\boxed{
F_K^{\rm mon}(X)=\frac{\Delta_K(X)}{\operatorname{lc}\Delta_K}
=\det(XI-T_K).
}
\tag{S2}
\]

The normalization positive at \(\xi=\zeta(7)\) differs from this by a
sign only. Its denominator exponents are therefore exactly

\[
c_K(p)=-\gamma_p(F_K^{\rm mon}),\qquad
\gamma_p(P)=\min_i v_p([X^i]P).
\tag{S3}
\]

The leading coefficient of \(F_K^{\rm mon}\) is one, so
\(\gamma_p(F_K^{\rm mon})\le0\) and \(c_K(p)\ge0\).

## 2. Exact negative spectral mass

Let \(F\in\mathbb Q_p[X]\) be monic of degree \(h\), and let
\(\lambda_1,\ldots,\lambda_h\) be its roots in a splitting field,
counted with multiplicity. Extend \(v_p\) with \(v_p(p)=1\), and set
\(\max(0,-v_p(0))=0\). Then

\[
\boxed{
-\gamma_p(F)
=\sum_{i=1}^{h}\max\{0,-v_p(\lambda_i)\}.
}
\tag{S4}
\]

For completeness, Gauss valuation is additive on products. To see the
absence of cancellation at a minimum coefficient, choose the smallest
index at which each factor attains its minimum coefficient valuation.
In the product coefficient at the sum of those two indices, their
product is the unique summand attaining the sum of the two minima.
Every other summand has strictly larger valuation. This proves
\(\gamma_p(PQ)=\gamma_p(P)+\gamma_p(Q)\).
Apply it to \(F=\prod_i(X-\lambda_i)\), for which
\(\gamma_p(X-\lambda_i)=\min(0,v_p(\lambda_i))\).

The multiplicativity used here is the ordinary Gauss-norm identity;
see [Kedlaya, Proposition 2.1.2][gauss]. The Newton-polygon interpretation
is classical: a segment of slope \(s\) and horizontal length \(m\)
corresponds to \(m\) roots of valuation \(-s\). See
[Stoll, Theorem 3.6][newton]. Thus (S4) is the sum of slope times length
over the positive-slope segments of the Newton polygon. Equivalently,
it is the vertical rise from its minimum height to the monic endpoint
\((h,0)\).

For the actual pencil (S2), define its negative valuation mass by

\[
\mathfrak n_p(T_K)
:=\sum_{\lambda\in\operatorname{Spec}(T_K)}
\max(0,-v_p(\lambda)),
\]

with algebraic multiplicities. Then

\[
\boxed{c_K(p)=\mathfrak n_p(T_K).}
\tag{S5}
\]

This is an equality, not a row-norm upper bound. It includes every
coefficient cancellation already present in the determinant. No
identification with a real Hilbert-space spectral measure is asserted.

## 3. Exact effect of integral centering and rescaling

Let \(\theta\in\mathbb Z_p\). Integral translation leaves the
negative valuation of each root unchanged:

\[
\max(0,-v_p(\lambda_i-\theta))
=\max(0,-v_p(\lambda_i)).
\]

If the root is outside the p-adic unit ball, the ultrametric inequality
is an equality because the two terms have different absolute values.
If it is inside that ball, its translate is also inside.

For a nonnegative integer \(s\), the monic rescaled polynomial is

\[
F_{\theta,s}(Y)=p^{sh}F(\theta+p^{-s}Y)
=\prod_i\bigl(Y-p^s(\lambda_i-\theta)\bigr).
\]

Writing \(e_i=\max(0,-v_p(\lambda_i))\), equation (S4) proves

\[
\boxed{
c_p(F_{\theta,s})=\sum_i(e_i-s)_+,
\qquad
c_p(F)-c_p(F_{\theta,s})=\sum_i\min(e_i,s).
}
\tag{S6}
\]

The project's exact full-functional distribution law has an integral
fixed point \(\theta_p\in p^7\mathbb Z_p\) and a centered scale
\(s=7m\). Equation (S6) therefore gives the exact spectral meaning of
its earlier bound \(0\le c_p(F)-c_p(F_{\theta_p,7m})\le7mh\).
At logarithmic depths \(m\le\lfloor\log_p(2K)\rfloor\), summing
this upper bound over \(p\mid q_K\) still gives only
\(O(K(\log K)^{3/2})=o(K^2)\).

Thus integral centering is harmless to the exact content, and scalar
rescaling clips a bounded amount from each negative spectral valuation.
This identity does not supply additional determinant-level cancellation.

## 4. A finite integral-plus-rank certificate

Let \(T\in M_h(\mathbb Q_p)\). Suppose an explicit decomposition is
given, possibly after a proved similarity transformation, of the form

\[
T=A+\sum_{j=1}^{m}p^{-s_j}U_jV_j,
\tag{S7}
\]

where \(s_j\in\mathbb N\),
\(A\in M_h(\mathbb Z_p)\),
\(U_j\in M_{h\times r_j}(\mathbb Z_p)\), and
\(V_j\in M_{r_j\times h}(\mathbb Z_p)\).
Then

\[
\boxed{
c_p(\det(XI-T))\le\sum_j s_jr_j.
}
\tag{S8}
\]

Proof: introduce independent variables \(y_j\) in place of
\(p^{-s_j}\). The determinant
\(\det(XI-A-\sum_j y_jU_jV_j)\) has coefficients in \(\mathbb Z_p\).
Its degree in \(y_j\) is at most \(r_j\): multilinearity selects
columns from the image of \(U_j\), and any term selecting more than
\(r_j\) such columns vanishes. Thus each surviving monomial has
valuation at least \(-\sum_j s_jr_j\) after substitution.
The ultrametric inequality proves (S8).

This certificate can use rational matrices: each required identity and
each assertion that an entry is p-integral is finite exact arithmetic.
The factor widths \(r_j\) and powers \(s_j\) then give an integer bound.
An asserted rank estimate without the factorization or its proof is not
a completed certificate.

Similarity causes no change to (S8), because it leaves the characteristic
polynomial unchanged. This is compatible with changing the actual Gram
basis: congruence transforms both coefficients of the affine pencil,
and the resulting normalized matrix changes by similarity.

For the moving primes, a proved bound

\[
\frac1K\sum_j s_{j,K,p}r_{j,K,p}
\le\Phi_K(p/K,p\bmod q_K)
\tag{S9}
\]

would construct the arithmetic profile required by the existing
[AHVR moving-window theorem][ahvr]. For filter primes, the same
decompositions give the direct budget

\[
\sum_{p\mid q_K}c_K(p)\log p
\le\sum_{p\mid q_K}\sum_j s_{j,K,p}r_{j,K,p}\log p.
\tag{S10}
\]

No decompositions with the needed cofinal total rank budget are supplied
here. Equations (S7)--(S10) specify a finite matrix proof object that can
exploit correlations unavailable to separate entrywise valuations.

The separate [Bernoulli-jet note][jets] constructs an actual first-layer
factorization for the polynomial quotient block,
\(P=P_{\rm int}+p^{-1}UV\), with an explicit finite rank bound.
That block is one component of the original Gram pencil. It is not the
normalized matrix \(T_K\) in (S1). Passing to \(T_K\) also involves the
leading matrix, pole residues, and harmonic diagonal; their valuation
costs must be retained. The valid immediate consequence is the actual
mixed-minor bound proved in that note, rather than a direct substitution
of its rank into (S8).

## 5. The two remaining prime sets

Let

\[
\mathcal P_K^{\rm rem}
=\{p:p\mid q_K\}\ \cup\ \{p:Z_K<p\le K/5\},
\qquad Z_K=K/[q_K(\log K)^2].
\]

These sets are disjoint eventually. Define

\[
R_K^{\rm rem}
=\sum_{p\in\mathcal P_K^{\rm rem}}
v_p(\operatorname{lc}\Delta_K)\log p,
\]

\[
\Gamma_K^{\rm rem}
=\sum_{p\in\mathcal P_K^{\rm rem}}
\gamma_p(\Delta_K)\log p,
\qquad
\eta_K^{\rm rem}=\Gamma_K^{\rm rem}/R_K^{\rm rem}.
\tag{S11}
\]

The ratio is used only at sufficiently large indices where the raw cost
is positive. It need not be nonnegative and is not a probability.
The exact remaining denominator cost is

\[
C_K^{\rm rem}
=R_K^{\rm rem}-\Gamma_K^{\rm rem}
=R_K^{\rm rem}(1-\eta_K^{\rm rem})\ge0.
\tag{S12}
\]

The existing small-nonfilter theorem gives

\[
\log L_{\rm small}(K)=C_K^{\rm rem}+\mathcal E_K,
\qquad0\le\mathcal E_K\le100K^2/\log K.
\tag{S13}
\]

Under the standing full AHVRPNT input and its existing paper lift,
[the moving-prime development][moving] evaluates the actual raw moving
cost as

\[
R_K^{\rm moving}
=\left(\frac{333}{400}+o(1)\right)K^2\log q_K.
\tag{S14}
\]

The raw filter cost is
\((333/800)K^2\log\log K+O(K^2)\).
The principal character estimate applied at
\(\lfloor\sqrt{\log K}\rfloor\) gives
\(\log q_K\sim\sqrt{\log K}\), and hence
\(\log\log K=o(\log q_K)\). Consequently

\[
\boxed{
\frac{R_K^{\rm rem}}{K^2\log q_K}\longrightarrow
\frac{333}{400}.
}
\tag{S15}
\]

This is an asymptotic for the raw leading coefficient, not for the
actual denominator cost. Its content must still be subtracted.

### The full raw expansion

The new moving calculation also makes the lower-order normalization
explicit. Put

\[
\alpha=\frac{333}{400},\qquad
\rho_q=\frac{\varphi(q)}q,\qquad
\sigma_q=\sum_{p\mid q}\frac{\log p}{p-1},
\]

\[
C_\beta=6\int_0^\beta\int_\beta^1\log(v^2-u^2)\,dv\,du,
\qquad \beta=\frac3{40}.
\]

The uniform raw filter calculation in [the arithmetic-attempt
note][arithmetic] gives
\(R_K^{\rm filter}/K^2=\alpha\sigma_{q_K}+o(1)\).
Adding equation (30a) of [the moving note][moving] yields

\[
\boxed{
\frac{R_K^{\rm rem}}{K^2}
=(1-\rho_{q_K})
\left\{\alpha\bigl[\log q_K+2\log\log K+\gamma_E
+\sigma_{q_K}\bigr]+C_\beta\right\}+o(1),
}
\tag{S15a}
\]

where \(\gamma_E\) is Euler's constant. This is an additive expansion:
the terms multiplied by \(\rho_{q_K}\) have been retained. The same
\(C_\beta\) occurs with a minus sign in the analytic energy, and with
the displayed plus coefficient in the raw cost. Section 7 makes their
cancellation explicit. The expansion does not estimate the content
that must be recovered.

## 6. One content-recovery frontier

Set

\[
\mathsf t_K=\log q_K\,(1-\eta_K^{\rm rem})\ge0.
\]

Equations (S12)--(S15) imply the exact liminf identity, allowing
\(+\infty\),

\[
\boxed{
\liminf_{K\to\infty}\frac{\log L_{\rm small}(K)}{K^2}
=\frac{333}{400}\liminf_{K\to\infty}\mathsf t_K.
}
\tag{S16}
\]

Indeed, for each fixed \(\epsilon>0\), the positive multiplier
\(R_K^{\rm rem}/(K^2\log q_K)\) is eventually between
\(333/400-\epsilon\) and \(333/400+\epsilon\). Multiply by
\(\mathsf t_K\ge0\), add the error from (S13), take lower limits, and let
\(\epsilon\downarrow0\). This proof requires no unjustified absolute
o(1) when \(\mathsf t_K\) is unbounded.

Thus the retained strict small-prime condition is exactly equivalent to

\[
\boxed{
\liminf_{K\to\infty}
\log q_K\,(1-\eta_K^{\rm rem})
<\frac{25493}{59940}.
}
\tag{S17}
\]

The rational constant is
\((25493/72000)/(333/400)=25493/59940\).
This condition is sufficient for irrationality through the retained
energy and integer-polynomial lattice argument. It is an equivalent
form of that sufficient budget, not an asserted equivalence with
irrationality itself.

More concretely, if a proof supplies a rational \(w\ge0\) and one
unbounded set \(\mathcal S\) with

\[
\limsup_{K\in\mathcal S}\mathsf t_K\le w
<\frac{25493}{59940},
\]

then the rational margin is

\[
\boxed{
\mathcal W_{\rm rem}(w)
=\frac{333}{400}w-\frac{25493}{72000}<0.
}
\tag{S18}
\]

The boundedness on this same set makes the multiplicative o(1) in
(S15) an absolute o(1) after multiplication by \(\mathsf t_K\). Hence
\(\limsup_{K\in\mathcal S}K^{-2}\log Q_K(\xi)
\le\mathcal W_{\rm rem}(w)<0\), which gives the usual positive-integer
contradiction for every hypothetical rational denominator.

No such cofinal bound for the actual \(\mathsf t_K\) has been proved in this
continuation. A negative numerical value of (S18) obtained by choosing
an arbitrary w would not be a witness without that bound.

## 7. Exact cancellation with the analytic normalization

The retained [energy identity][energy] has the form

\[
U_{\rm var}=\mathcal E_*-C_\beta,\qquad
\mathcal E_*=
\sup_\nu\left\{
I_\square(\nu)+\int(V(x)-2\pi x)\,d\nu(x)
\right\},
\]

where \(\nu\) is a positive measure on \([0,\infty)\) of mass
\(\lambda=37/40\) and finite first moment,

\[
I_\square(\nu)=\iint\log|x^2-y^2|\,d\nu(x)d\nu(y),
\]

\[
V(x)=6\int_0^\beta\log(x^2+t^2)\,dt
-\int_\beta^1\log(x^2+t^2)\,dt.
\]

The same source proves the finite upper bound

\[
\mathcal E_*
\le 2\lambda^2\log(\lambda/2)-3\lambda^2-\lambda/100.
\]

Let \(C_{\rm large}=208507/72000\) be the retained large-prime
cost allowance, and abbreviate

\[
B_K=\alpha(1-\rho_{q_K})
\bigl[\log q_K+2\log\log K+\gamma_E+\sigma_{q_K}\bigr].
\]

The analytic upper bound, the large-prime allowance, the small-nonfilter
error, and (S15a) give, with an error tending to zero,

\[
\begin{aligned}
K^{-2}\log Q_K(\xi)
&\le \mathcal E_*-C_\beta+C_{\rm large}
   +R_K^{\rm rem}/K^2-\Gamma_K^{\rm rem}/K^2+o(1)\\
&=\mathcal E_*+C_{\rm large}+B_K
   -\Gamma_K^{\rm rem}/K^2-\rho_{q_K}C_\beta+o(1).
\end{aligned}
\]

Since \(\rho_{q_K}\to0\) and \(C_\beta\) is fixed, this proves

\[
\boxed{
K^{-2}\log Q_K(\xi)
\le \mathcal E_*+C_{\rm large}
-\left(\Gamma_K^{\rm rem}/K^2-B_K\right)+o(1).
}
\tag{S19}
\]

Thus the new AHVR arithmetic calculation cancels the real normalization
constant at the displayed order. This cancellation is an exact connection
between two project identities; it is not additional determinant content.

For example, define \(D_K^{\rm rec}=\Gamma_K^{\rm rem}/K^2-B_K\).
If a proof gives one unbounded index set \(\mathcal S\) and a real
number \(d_*\) with

\[
\liminf_{K\in\mathcal S}D_K^{\rm rec}\ge d_*
>\mathcal E_*+C_{\rm large},
\tag{S20}
\]

then (S19) yields a negative quadratic margin along that same set.
A finite rational certificate can replace \(\mathcal E_*\) by any proved
rational upper bound, and require \(d_*\) to exceed that bound plus
\(C_{\rm large}\). No lower bound meeting (S20) is supplied here.
The simpler rational frontier (S17) remains available without introducing
the variational constant.

There is an exact consistency check at this precision. Combining (S13)
and (S15a), without assuming a bounded small-prime cost, gives

\[
\boxed{
D_K^{\rm rec}
=C_\beta-\frac{\log L_{\rm small}(K)}{K^2}+o(1).
}
\tag{S21}
\]

In particular \(D_K^{\rm rec}\le C_\beta+o(1)\). It is a signed
renormalized content quantity; neither it nor the lower-bound parameter
\(d_*\) is required to be nonnegative. Equations (S19)--(S21) normalize the
same actual budget and do not supply a new recovery estimate.

## Sources and evidence

The spectral identities and matrix-factor bound are proved above;
their underlying Gauss/Newton facts are cited at their use. The actual
pencil is the retained project pencil. The raw moving-cost asymptotic
is the separate newly derived arithmetic/AHVR result, and all its
hypotheses are retained here. The full literal AHVR statement remains
the standing input; its existing GRH lift is used on paper.

The new filter-content theorem in
[FILTER_CONTENT_UNIT_SQUARE.md](https://github.com/randogelist/attack-on-stokes/blob/a560431ebb126f793d98d97e42904cbf6ea8274b/attack-on-zeta-odd/Zeta7Spine/FILTER_CONTENT_UNIT_SQUARE.md) proves a
positive quadratic saving and an explicit ceiling for its pointwise
divisibility method. That ceiling is not a bound on actual determinant
content. Neither that theorem nor the present reformulation proves
(S17) or produces a negative actual witness packet.

An independent mathematical review found no concrete defect in the
Gauss valuation proof, the exact centering and rescaling identity, the
finite factor certificate, the combined raw expansion, or the liminf
frontier. The added normalization cancellation and its signed consistency
identity also received an independent mathematical review. This review
supplies paper-level scrutiny, not native evidence.

No Lean, Lake, kernel execution, numerical pilot, explicit hashing,
runtime-state polling, final certification, or new native result is
claimed. Earlier immutable native requests keep their original scope.

[content]: https://github.com/randogelist/attack-on-stokes/blob/e7f610589afbd54d95cec3effcee811809cf298d/attack-on-zeta-odd/Zeta7Spine/CONTENT_RECOVERY_RATE.md
[harmonic]: https://github.com/randogelist/attack-on-stokes/blob/9df9e6065abe10524ba06c92f03ed11784fce591/Irrationality-snipa/ZETA7_PADIC_HARMONIC_BLOCK_SEPARATION.txt
[ahvr]: https://github.com/randogelist/attack-on-stokes/blob/9df9e6065abe10524ba06c92f03ed11784fce591/attack-on-zeta-odd/Zeta7Spine/AHVRPNT_WITNESS_SPECIALIZATION.md
[moving]: https://github.com/randogelist/attack-on-stokes/blob/d3131d379be7db444c989df611cfc4b701810b81/attack-on-zeta-odd/Zeta7Spine/MOVING_PRIME_LOCAL_BASIS_AND_CONTENT.md
[jets]: https://github.com/randogelist/attack-on-stokes/blob/d3131d379be7db444c989df611cfc4b701810b81/attack-on-zeta-odd/Zeta7Spine/BERNOULLI_JET_RANK_AND_LOEWNER.md
[arithmetic]: https://github.com/randogelist/attack-on-stokes/blob/9df9e6065abe10524ba06c92f03ed11784fce591/Irrationality-snipa/ZETA7_COFINALITY_ARITHMETIC_ATTEMPT_20261206.md
[energy]: https://github.com/randogelist/attack-on-stokes/blob/9df9e6065abe10524ba06c92f03ed11784fce591/Irrationality-snipa/ZETA7_COLLISION_MINORS_AND_ENERGY.txt
[gauss]: https://www.cambridge.org/core/books/abs/padic-differential-equations/newton-polygons/11C99A0CA10D9662377565CCA1BC7EB5
[newton]: https://mathe2.uni-bayreuth.de/stoll/teaching/pAdicAnalysis-WS2015/Skript-pAdicAnalysis-pub-screen.pdf
