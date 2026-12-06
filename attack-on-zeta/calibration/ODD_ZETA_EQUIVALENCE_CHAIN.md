# Uniform odd-zeta admission: an exact equivalence chain

The selected name for the uniform arithmetic conjecture (U) in this note
is [CONJECTURE_ZETA_ODD](../CONJECTURE_ZETA_ODD.md). Its canonical
all-weight rational family and exact seventh-zeta specialization are now
defined in the named anchor spine. The mathematical statement is unchanged.

## Scope, conjecture, and evidence

This is a B-Tier mathematical development of the identities assembled in
[ODD_ZETA_THEOREM_ATTACHMENTS.md](ODD_ZETA_THEOREM_ATTACHMENTS.md), reviewed at
source commit 67e2e1b273c631360f8883d61a20ab6d8c975d8b.

The conjecture is retained as an ordinary hypothesis:
\[
\tag{U}
\forall m\in\mathbb N,\ m\ge1,\
\forall B\in\mathbb N,\ B\ge1,\
\exists J\ge0,\ n\ge1:\quad
Bq_{2m+1,J+1,n}\delta_{2m+1,J,n}<1.
\]
Every equivalence below is established from the structural identities.
None proves (U). Taking (U) as an input gives every equivalent statement
and the existing irrationality conclusion.

Prepared source:

- [UniformAdjacentSaturation.lean](../OddZetaConditional/UniformAdjacentSaturation.lean)
  proves the scalar rational/integer finite-check and admission equivalences.
- [Zeta7UniformGramAttachment.lean](../OddZetaConditional/Zeta7UniformGramAttachment.lean)
  specializes those equivalences to the actual existing seventh-zeta family.
- [UniformAdjacentAdmission.lean](../OddZetaConditional/UniformAdjacentAdmission.lean)
  supplies the previous-error equivalence and generic irrationality receiver.

**PREPARED_SOURCE:** these new/extended Lean proof bodies have been inspected
statically, without execution. The matrix realization, operator construction,
global sequence, and asymptotic consequences in this note are on-paper
derivations, not claims that their full Lean implementations have passed.
No research axiom is added by the new modules. The project goal and native
execution policy are unchanged.

## 1. Fixed objects and structural identities

Fix odd \(s=2m+1\ge3\), write \(\alpha=\zeta(s)\), and let \(L_J^{(s)}\)
be the literal rational Euler truncations. The positive tail measure gives
\[
E_J^{(s)}=\alpha-L_J^{(s)}
=\int_0^{1/2}y^J\,d\mu_s(y).
\]
For \(n\ge1\), abbreviate
\[
H=[E_{J+i+j}^{(s)}]_{0\le i,j<n},\qquad
L=[L_{J+i+j}^{(s)}]_{0\le i,j<n},\qquad
u=(1,\ldots,1)^\top.
\]
Then \(H=\alpha uu^\top-L\succ0\). The previous and advanced rational
determinant roots are
\[
\rho_0=\rho_{s,J,n}=p_0/q_0,\qquad
\rho_1=\rho_{s,J+1,n}=p_1/q_1
\]
in lowest terms, \(q_0,q_1>0\). Set
\[
e_0=\alpha-\rho_0,\quad e_1=\alpha-\rho_1,\quad
\delta=\rho_1-\rho_0=e_0-e_1.
\]
The starting identities are
\[
e_0=\min_{u^\top a=1}a^\top Ha
=\frac1{u^\top H^{-1}u}>0,\qquad
0<e_1\le e_0/2.
\]
Consequently \(e_0/2\le\delta<e_0\) and \(0<e_1\le\delta\).

The generic finite minimum and determinant declarations already occur in
[PositiveQuadraticMinimum](../OddZetaConditional/PositiveQuadraticMinimum.lean)
and
[PositiveRankOneDeterminant](../OddZetaConditional/PositiveRankOneDeterminant.lean).
The actual seventh-zeta providers are assembled in
[Zeta7EulerStructuralClosure](../OddZetaConditional/Zeta7EulerStructuralClosure.lean).

All quantities subsequently indexed by \((s,J,n)\) use these exact roots.

## 2. A rational Gram matrix within a factor two of the original Gram matrix

Define
\[
\boxed{R=\rho_1uu^\top-L=H-e_1uu^\top.}
\]
It is a rational symmetric matrix, computed from the advanced root and the
previous rational pencil.

The constrained minimum implies, for every \(a\),
\[
e_0(u^\top a)^2\le a^\top Ha.
\]
For \(u^\top a\ne0\), normalize \(a\) to have readout one; for zero readout
the inequality is immediate. Therefore
\[
a^\top Ra
=a^\top Ha-e_1(u^\top a)^2
\ge(1-e_1/e_0)a^\top Ha
\ge\tfrac12a^\top Ha.
\]
Also \(R\preceq H\). Hence
\[
\boxed{\tfrac12H\preceq R\preceq H,\qquad R\succ0.}
\]
This construction uses no arithmetic conjecture and no irrationality
assumption.

On \(u^\top a=1\), the rank-one subtraction is constant, giving
\[
\boxed{\min_{u^\top a=1}a^\top Ra=e_0-e_1=\delta.}
\]
The minimizing direction is the same as for \(H\), and it is rational:
\[
c=\frac{R^{-1}u}{u^\top R^{-1}u}\in\mathbb Q^n,\qquad u^\top c=1.
\]

Now include the actual reduced denominator:
\[
Q=q_1R\in M_n(\mathbb Q),\qquad
\gamma=q_1\delta>0,\qquad
g=u^\top Q^{-1}u.
\]
Then
\[
\boxed{
\min_{u^\top a=1}a^\top Qa=\gamma,\qquad
g=\frac1\gamma,\qquad
c^\top Qc=\gamma.
}
\]

This is an exact rational Gram realization of the arithmetic cost. It is
stronger than merely associating a positive operator to the zeta measure.

The original Gram gain \(\mathcal K=u^\top H^{-1}u\) remains related by
\[
\frac{\mathcal K}{q_1}\le g\le2\frac{\mathcal K}{q_1}.
\]
Thus unboundedness of either gain is equivalent. At a fixed budget,
\(B\gamma<1\) is exactly \(g>B\); it is only comparable, within factor two,
to \(\mathcal K/q_1>B\).

The matrices \(R_{s,J,n}\) need not be consistent principal sections of a
single infinite moment matrix. Their construction depends on the advanced
root of each finite section. The direct sum used below respects this fact.

## 3. Exact primitive integer form and a denominator obstruction

Define the positive integer
\[
\boxed{\Delta=p_1q_0-p_0q_1>0.}
\]
The root difference gives the exact identities
\[
\delta=\frac{\Delta}{q_0q_1},\qquad
\boxed{\gamma=\frac{\Delta}{q_0},\quad g=\frac{q_0}{\Delta}.}
\]
Therefore the finite certificate is
\[
\boxed{Bq_1\delta<1\iff B\Delta<q_0.}
\]
The negative integer witness \(B\Delta-q_0<0\) excludes target
denominators at most \(B\). The all-\(B\) quantifier is needed for
irrationality.

The formula can be reduced further. Let
\[
d=\gcd(q_0,q_1),\qquad a=q_0/d,\qquad b=q_1/d,\qquad t=\Delta/d.
\]
Because both original fractions are reduced,
\[
\gcd(\Delta,q_0)=\gcd(\Delta,q_1)=d.
\]
For example, reducing \(\Delta\) modulo \(q_0\) gives \(-p_0q_1\), and
\(\gcd(p_0,q_0)=1\). Thus
\[
\gcd(t,a)=\gcd(t,b)=\gcd(a,b)=1,\qquad
\gamma=\frac ta
\]
is in lowest terms, and the certificate is exactly \(Bt<a\).

Two useful consequences follow:

1. A successful threshold-\(B\) pair satisfies
   \(q_0/\gcd(q_0,q_1)>B\).
2. If \(q_0\mid q_1\), then \(\gamma\) is a positive integer, and this
   pair cannot certify even \(B=1\).

Thus the relevant denominator growth must include an unbounded part of
the previous denominator outside the common divisor with the advanced
denominator. Growth of nested denominators alone cannot supply the
conjecture. This necessary condition is not sufficient.

## 4. Schur-complement collapse and integer determinant negativity

Choose the unimodular basis
\[
T=[e_0,\ e_1-e_0,\ e_2-e_1,\ldots,e_{n-1}-e_{n-2}],
\]
so \(u^\top T=(1,0,\ldots,0)\). Write
\[
T^\top QT=
\begin{pmatrix}
a&b^\top\\ b&C
\end{pmatrix},
\qquad C\succ0.
\]
For \(n=1\), the lower block is empty. Minimizing with the first
coordinate equal to one gives
\[
\boxed{
\gamma=a-b^\top C^{-1}b
=\frac{\det Q}{\det C},
}
\]
with empty determinant one. Thus \(\inf\gamma=0\) is collapse of a
distinguished rational Schur complement in a lattice-preserving basis.

It is not generally equivalent to \(\lambda_{\min}(Q)\to0\) when the
dimension varies. For example, \(Q=I_n\) has minimum normalized energy
\(1/n\), although its smallest ordinary eigenvalue is always one.

There is also a finite integer determinant test. Choose an integer
\(h\ge1\) clearing the entries of \(Q\), and put \(C_{\mathbb Z}=hQ\).
Then \(C_{\mathbb Z}\) is positive definite with integer entries.
For integer \(B\ge1\), the determinant lemma gives
\[
\det(BC_{\mathbb Z}-huu^\top)
=B^{n-1}
\left(B\det C_{\mathbb Z}
-hu^\top\operatorname{adj}(C_{\mathbb Z})u\right).
\]
Hence
\[
\boxed{
B\gamma<1
\iff
\det(BC_{\mathbb Z}-huu^\top)<0.
}
\]
The rank-one subtraction can create at most one negative eigenvalue.
The test uses finite integer data; the simplest equivalent integer test
remains \(B\Delta<q_0\).

## 5. Exact GGH packet-score saturation

Give \(\mathbb R^n\) the Hilbert norm
\[
\|a\|_Q^2=a^\top Qa
\]
and take the scalar readout \(\ell(a)=u^\top a\). At residual \(1\), the
actual score formula in [Spine/GGH.lean](../../Spine/GGH.lean) becomes
\[
F_Q(a)
=1-(1-u^\top a)^2-a^\top Qa
=2u^\top a-a^\top(Q+uu^\top)a.
\]
Its unique maximizing vector and value are
\[
a_*=(Q+uu^\top)^{-1}u,\qquad
\boxed{
\sigma:=\max_aF_Q(a)
=u^\top(Q+uu^\top)^{-1}u
=\frac g{1+g}
=\frac1{1+\gamma}
=\frac{q_0}{q_0+\Delta}.
}
\]
The optimizer and score are rational.

There is an exact one-dimensional reduction. Use the normalized
minimizer \(c\) from Section 2 and put \(a=tc\). Then
\[
F_Q(tc)=2t-(1+\gamma)t^2.
\]
Its maximum occurs at \(t=\sigma\) and equals \(\sigma\). Every other
direction contributes a nonnegative additional energy cost, so this is
also the full maximum.

For each finite block,
\[
\boxed{
\begin{aligned}
Bq_1\delta<1
&\iff B\Delta<q_0\\
&\iff \sigma>\frac B{B+1}\\
&\iff \exists a\in\mathbb Q^n:
F_Q(a)>\frac B{B+1}.
\end{aligned}
}
\]
There is no factor-two loss in these equivalences.

Thus the relevant GGH condition is saturation arbitrarily close to the
entire residual energy:
\[
\boxed{U_s\iff\sup_{J,n}\sigma_{s,J,n}=1.}
\]
Each finite score is strictly below one, because \(\gamma>0\).

For example, the actual seventh-zeta block \(J=0,n=1\) has
\(\rho_0=0\), \(\rho_1=32/63\), \(Q=[32]\), and \(\sigma=1/33\).
Its optimal coefficient is \(1/33\), and it does not meet the
threshold-one score \(1/2\). Saturation is a genuine cofinal requirement.

This is a literal instance of the packet-score formula with an explicit
rational Hilbert metric and readout. It is not the native NSE graph
derivative or residual. The native identification would require a
separate theorem.

## 6. Closed readout operators and an exact spectral-edge criterion

Fix \(s\) and enumerate the pairs \((J,n)\) as \(\beta_1,\beta_2,\ldots\).
Let
\[
\mathcal H_s=\bigoplus_j(\mathbb R^{n_j},Q_{s,\beta_j}),
\qquad
\mathcal Y_s=\ell^2(\mathbb N;\mathbb R).
\]
Define the diagonal readout
\[
\mathcal L_sx=(u_j^\top x_j)_j,\qquad
D(\mathcal L_s)=
\left\{x:\sum_j|u_j^\top x_j|^2<\infty\right\}.
\]
It is densely defined, because it contains finite block-supported
vectors. It is closed, as convergence in its graph determines each
coordinate through a continuous finite-dimensional functional.

The squared norm of the \(j\)-th block functional is \(g_{s,\beta_j}\).
Consequently
\[
U_s\iff\mathcal L_s\text{ has no bounded extension}.
\]
Its output Gram operator is
\[
\mathcal G_s=\mathcal L_s\mathcal L_s^*
=\operatorname{diag}(g_{s,\beta_j}).
\]
The bounded regularized score operator and its defect are
\[
\mathcal S_s
=\mathcal G_s(I+\mathcal G_s)^{-1}
=\operatorname{diag}(\sigma_{s,\beta_j}),
\qquad
\mathcal D_s=I-\mathcal S_s
=\operatorname{diag}\left(\frac{\gamma_{s,\beta_j}}{1+\gamma_{s,\beta_j}}\right).
\]
Use their complexifications for the usual spectral terminology.

Every score lies in \((0,1)\). Hence one is never an eigenvalue of
\(\mathcal S_s\), and \(\mathcal D_s\) is injective. For each fixed \(s\),
\[
\boxed{
\begin{aligned}
U_s
&\iff \sup_jg_{s,\beta_j}=\infty\\
&\iff \|\mathcal S_s\|=1\\
&\iff 1\in\operatorname{spec}_{\rm cont}(\mathcal S_s)\\
&\iff 1\in\operatorname{spec}_{\rm ess}(\mathcal S_s)\\
&\iff 0\in\operatorname{spec}_{\rm cont}(\mathcal D_s)\\
&\iff\operatorname{range}\mathcal D_s
       \text{ is dense and not closed}.
\end{aligned}
}
\]
If \(g_j\) is unbounded, choose distinct labels with
\(\sigma_j\to1\); their coordinate vectors form an orthonormal Weyl
sequence. If \(g_j\le C\), then
\(\mathcal S_s\le C/(1+C)I\), which leaves a positive spectral gap.

The defect need not be compact: the conjecture gives a cofinal selection
of small diagonal entries, not decay along every label in a fixed
enumeration. On a selected sequence with \(\gamma_j\to0\), its restriction
is compact and injective with eigenvalues tending to zero.

One may also express the score edge as nonuniform stability:
\(\mathcal S_s^k x\to0\) for every fixed \(x\), while under \(U_s\),
\(\|\mathcal S_s^k\|=1\) for every \(k\ge1\). Strong convergence follows by
dominated convergence of the diagonal coordinate sum.

## 7. Rationality would force an explicit spectral gap

Suppose \(\alpha=\zeta(s)=a/b\) in lowest terms. The advanced root lies
strictly below \(\alpha\), so
\[
bq_1(\alpha-p_1/q_1)=aq_1-bp_1
\]
is a positive integer. Since \(\alpha-p_1/q_1=e_1\le\delta\),
\[
\gamma=q_1\delta\ge1/b.
\]
Therefore
\[
\boxed{
\zeta(s)=a/b
\Longrightarrow
\mathcal S_s\preceq\frac b{b+1}I,
\qquad
\mathcal D_s\succeq\frac1{b+1}I.
}
\]
The conjecture removes every possible rational-denominator spectral gap.

All preceding admission statements therefore imply irrationality.
The converse from irrationality to this family's admission has not been
proved.

There is no generic converse based only on positive half-contracting
approximations. For example, let \(\alpha=\sqrt2\),
\(q_J=8^{J+1}\), and
\[
p_J=2\left\lfloor q_J\alpha/2\right\rfloor-1,\qquad r_J=p_J/q_J.
\]
The odd numerator makes \(q_J\) the reduced denominator. The errors obey
\[
1/q_J<\alpha-r_J<3/q_J,\qquad
0<\alpha-r_{J+1}<(\alpha-r_J)/2,
\]
but \(q_{J+1}(r_{J+1}-r_J)>5\). Thus even the threshold-one admission
fails for this irrational target. This does not rule out a special
converse for the literal Euler family; it identifies what still needs
a family-specific arithmetic theorem.

## 8. Uniformity over all odd indices: one monotone rational sequence

A joint supremum over all odd indices is too weak. It could equal one
because of a single successful weight, or because the individual
suprema approach one while each remains below one.

Let the odd-index label be \(m\ge1\), and use the fixed positive weights
\(w_m=2^{-m}\). For \(N\ge1\), define
\[
M_{m,N}=
\max_{\substack{J\ge0,\ n\ge1\\J+n\le N}}
\sigma_{2m+1,J,n},
\qquad
\boxed{
A_N=\sum_{m=1}^{N}2^{-m}M_{m,N},
\quad D_N=1-A_N.
}
\]
The maximum is over a nonempty finite set. Every entry is rational and
is obtained from literal finite Euler sums and rational determinant roots.
Thus \(A_N,D_N\) are effectively computable rational numbers.
No numerical zeta evaluation is used: for the rational affine pencil
\(\Phi(X)=\det[X-L_{J+i+j}^{(s)}]\), its root is
\(-\Phi(0)/(\Phi(1)-\Phi(0))\), with nonzero denominator supplied by the
structural determinant identity. The first aggregate term is \(A_1=1/6\).

The sequence \(A_N\) is nondecreasing and
\[
0<A_N<1,\qquad D_N\ge2^{-N}>0.
\]
Its limit is
\[
\lim_N A_N
=\sum_{m\ge1}2^{-m}\sup_{J,n}\sigma_{2m+1,J,n}.
\]
Each supremum is at most one, and every weight is positive. Consequently
\[
\boxed{
U\iff A_N\uparrow1\iff D_N\downarrow0.
}
\]
This is one scalar rational exhaustion conjecture equivalent to the
entire uniform admission.

It has an effective finite-prefix interpretation:
\[
\boxed{
D_N<\frac{2^{-M}}{B+1}
\Longrightarrow
\forall m\le M,\ m\ge1,\
\exists J+n\le N:\quad Bq_1\delta<1.
}
\]
The displayed bound forces \(N\ge M\). For each \(m\le M\),
\(D_N\ge2^{-m}(1-M_{m,N})\), so the bound gives
\(M_{m,N}>B/(B+1)\), and the finite-score equivalence applies.

Conversely, assuming (U), each fixed finite collection of scores can be
made arbitrarily close to one; the geometric tail then gives \(D_N\to0\).
An exact-rational search for a suitable \(N\) halts under (U), with no
runtime estimate asserted.

If a particular \(\zeta(2m+1)=a/b\) were rational, Section 7 would give
the explicit global obstruction
\[
\boxed{
D_N\ge\frac{2^{-m}}{b+1}\qquad\text{for every }N.
}
\]
When \(N<m\), the missing geometric tail already gives this bound.

## 9. Global operator and atomic-window equivalents

Let \(\mathcal S=\bigoplus_{m\ge1}\mathcal S_{2m+1}\), and let \(P_m\)
be the sector projections. Impose fixed positive mass in every sector:
\[
\|P_mx\|^2=2^{-m}.
\]
Then
\[
\boxed{
U\iff
\sup_{\|P_mx\|^2=2^{-m}\ \forall m}
\langle x,\mathcal Sx\rangle=1.
}
\]
The supremum is
\(\sum_m2^{-m}\|\mathcal S_{2m+1}\|\). The fixed-sector-mass constraint
prevents an approximate maximizing vector from discarding a failed odd
index. The ordinary condition \(\|\mathcal S\|=1\) alone is insufficient.

For the measure formulation, take the fixed atomic law
\[
\mu_\zeta(\{m\})=2^{-m}.
\]
Let \(S_{B,K}\) comprise labels \(m\) with some threshold-\(B\)
certificate of cost \(m+J+n\le K\). These are finite measurable trace
sections. Then
\[
\boxed{
U\iff
\forall B\ge1,\quad
\sup_K\mu_\zeta(S_{B,K})=1.
}
\]
Equivalently,
\[
\forall B,M\ge1\ \exists K\
\forall\,1\le m\le M\
\exists J,n:\quad m+J+n\le K,\quad Bq_1\delta<1.
\]
It suffices to take the diagonal thresholds \(B=M\).

The exact global trace witness selects one finite certificate for each
\(B\), with the same label \(m\). Countable choice gives equality between
its trace image and the intersection of all window trace images. This
matches the generic \(\mathrm{Windows.Realizes}\) interface in
[MMSM/Window.lean](../../B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror/MMSM/Window.lean).
No analytical gluing condition is introduced by this arithmetic model.
The mass provider remains equivalent to (U).

## 10. Actual minor identities sharpen the arithmetic target

First, take any integer representatives of the previous and advanced
affine pencils, \(A_iX-B_i\), with \(A_i>0\). Put
\[
g_i=\gcd(A_i,|B_i|),\qquad C_{\rm cross}=A_0B_1-B_0A_1>0.
\]
Reducing the two roots gives
\[
\Delta=\frac{C_{\rm cross}}{g_0g_1},\qquad
\boxed{\gamma=\frac{C_{\rm cross}}{A_0g_1}.}
\]
Therefore the exact finite certificate is
\[
\boxed{B\,C_{\rm cross}<A_0g_1.}
\]
Only the advanced primitive content \(g_1\) survives in this cost
expression. Scaling either integer pencil by a positive integer cancels
from the ratio. This is the exact adjacent-pair counterpart of the earlier
original-Gram gain versus reduced-denominator comparison.

The seventh-zeta
[degree-escape arithmetic note](ZETA7_EULER_DEGREE_ESCAPE_ARITHMETIC.md)
already gives positive integral minors and the actual primitive gcd with
\[
q_{J+1,d}\delta_{J,d}
=
\frac{U_{J,d+1}U_{J+1,d}}{g_{J+1,d}V_{J,d}}.
\]
Here \(d=n-1\) is polynomial degree; \(g_{J+1,d}\) denotes the primitive
integer gcd, not the readout gain \(g\) above. Its construction uses a
common integer clearing multiple for the actual Euler coefficients.

It follows exactly that
\[
\sigma_{J,d}
=
\frac{g_{J+1,d}V_{J,d}}
{g_{J+1,d}V_{J,d}+U_{J,d+1}U_{J+1,d}},
\]
and the finite certificate is
\[
B\,U_{J,d+1}U_{J+1,d}
<
g_{J+1,d}V_{J,d}.
\]
This is an existing positive-minor arithmetic target for score saturation.

The companion
[analytic note](ZETA7_EULER_DEGREE_ESCAPE_ANALYSIS.md)
and the arithmetic note derive on paper
\[
J\to\infty,\quad d=o(J)
\quad\Longrightarrow\quad
\liminf\frac{\log(q_{J+1,d}\delta_{J,d})}{J}
\ge\frac43\log2.
\]
For the new score this yields
\[
\sigma_{J,d}\to0,\qquad
\limsup\frac{\log\sigma_{J,d}}J\le-\frac43\log2.
\]
Thus this regime moves away from saturation. For the actual seventh-zeta
family, successful witnesses with budgets tending to infinity require
unbounded degree; successful sufficiently large shifts require degree
at least a positive multiple of the shift. Bounded-shift, growing-degree
paths remain unexcluded. These asymptotic extensions have paper status,
not new native acceptance.

## 11. The complete chain and its exact endpoint

Under the established Euler moment, minimum-energy, rational-root, and
half-contraction identities, the following are equivalent:
\[
\boxed{
\begin{gathered}
\text{Uniform adjacent admission (U)}
\\ \Longleftrightarrow\
\forall s\text{ odd}\ge3,\quad\inf_{J,n}\frac{\Delta_{s,J,n}}{q_{s,J,n}}=0
\\ \Longleftrightarrow\
\forall s\text{ odd}\ge3,\quad
\inf_{J,n}\min_{u^\top a=1}a^\top Q_{s,J,n}a=0
\\ \Longleftrightarrow\
\forall s\text{ odd}\ge3,\quad\sup_{J,n}u^\top Q_{s,J,n}^{-1}u=\infty
\\ \Longleftrightarrow\
\forall s\text{ odd}\ge3,\quad\sup_{J,n}\max_aF_{Q_{s,J,n}}(a)=1
\\ \Longleftrightarrow\
\forall s\text{ odd}\ge3,\quad
0\in\operatorname{spec}_{\rm cont}(\mathcal D_s)
\\ \Longleftrightarrow\
\forall B\ge1,\quad\sup_K\mu_\zeta(S_{B,K})=1
\\ \Longleftrightarrow\
A_N\uparrow1
\\ \Longrightarrow\
\forall m\ge1,\quad\zeta(2m+1)\notin\mathbb Q.
\end{gathered}
}
\]
The alternative original-Gram form is
\[
\forall s\text{ odd}\ge3,\quad
\sup_{J,n}\frac{u^\top H_{s,J,n}^{-1}u}{q_{s,J+1,n}}=\infty.
\]
It is equivalent at the cofinal level by the factor-two comparison.

No reverse arrow from irrationality is asserted. No fixed positive packet
score, ordinary joint spectral norm, unweighted compactness statement, or
native NSE identification replaces the quantified arithmetic saturation.

The productive theorem now has three interchangeable working forms:

- **Arithmetic:** \(\Delta/q_0\) becomes arbitrarily small for each odd weight.
- **GGH score:** the rational, denominator-weighted packet score saturates one.
- **Uniform scalar:** the single monotone rational sequence \(A_N\) tends to one.

All three express the same conjectural input, with explicit identities
connecting their finite certificates.

## 12. QQRH attachment

[ODD_ZETA_QQRH_ATTACHMENT.md](ODD_ZETA_QQRH_ATTACHMENT.md) extends this
chain using the exact arithmetic slope
\(m_{s,J,n}=\gamma_{s,J,n}^{-1/2}\). Its native cutoff satisfies
\[
\operatorname{slopeCutoff}(m_{s,J,n})
=1-2\sigma_{s,J,n}=2d_{s,J,n}-1.
\]
Adjacent admission is exactly cofinality of these slopes. Under admission,
native QQRH on this arithmetic grid is equivalent to native all-slope
QQRH. The explicit combined condition is precisely admission together
with all-slope QQRH; neither condition is removed.

The same attachment constructs a scalar resolvent of the arithmetic
defect operator. Admission is equivalent to zero being its sharp
Herglotz-preserving shift boundary. A proposed comparison with actual
finite Riesz/Bernstein defects identifies the additional arithmetic
estimate needed for a canonical QQRH-to-admission implication.

The further
[exact spectral comparison](ODD_ZETA_QQRH_SPECTRAL_COMPARISON.md)
identifies sampled native QQRH with the inequality \(b_\Lambda\le a_s\)
between the canonical zero-angular defect and the arithmetic spectral
gap. Its finite Riesz mixture and the present \(D_N=1-A_N\) combine into
one nonnegative finite scalar sequence whose convergence to zero is
equivalent to uniform admission together with all-slope QQRH.

