# AHVRPNT specialization to a moving prime window and a conditional zeta-seven witness

Branch: main  
Target: B-Tier  
Date: 2026-12-06  
Evidence: paper derivation and read-only source inspection.

This note gives a precise use of the project's full AHVRPNT input in
the retained zeta-seven determinant problem. The existing anchored
analytic lift supplies Dirichlet GRH on paper. Its classical uniform
prime estimate then controls a valuation profile on the entire moving
band \(Z_K<p\le K/5\), including its shrinking normalized lower endpoint.
An endpoint bounded-variation norm avoids any inverse-cutoff factor.

The resulting theorem converts two arithmetic providers, on the same
cofinal indices, into a rational negative witness margin. The required
filter-content rate and sufficiently small moving-band profile have
not been proved here. No actual negative packet or irrationality
conclusion is claimed.

A further arithmetic derivation supplies an explicit profile whose
principal integral is (407/160)*log(q_K)+O(1), improving the previous
profile of asymptotic size 20*q_K. A separate finite specialization
gives a prime-energy ceiling 1/168 throughout an explicit rational
interval containing actual zeta(7), under stated cutoff gates.

## 1. Exact AHVRPNT input and its uniform consequence

Use the full literal standing AHVRPNT hypothesis described in
[AHVRPNT_ONLY_DIRICHLET_GRH_ANALYTIC_LIFT.txt][lift], Sections 1--2.
For every actual primitive Dirichlet character, its SharpReconstruction
assertion quantifies convergence against every real continuous
compactly supported test. Denote this complete input by
\(\mathsf{AHVR}_{\mathrm{full}}\).

The inspected source distinguishes that admitted standing hypothesis
from a verified premise-free theorem. Its Sections 3--5 prove on paper
the moving-Abel and anchored holomorphic lift, giving

\[
\mathsf{AHVR}_{\mathrm{full}}
\quad\Longrightarrow\quad
\text{PrimitiveDirichletGRH}.
\tag{1}
\]

The anchored argument uses local real-part \(L^1\) control, a disk
first-moment identity, and an Euler-normalized anchor. It does not
assume zero-freeness in the half-plane that it subsequently proves.
The source also states the remaining formal provider:
the inspected native capstone still receives HarmonicOnlyTarget.
Equation (1) is the existing paper implication used here, not a new
native completion of that provider.

The classical GRH estimate gives an absolute constant \(C\) such that,
uniformly over moduli \(q\ge1\), all Dirichlet characters modulo \(q\),
and \(x\ge2\),

\[
\theta(x,\chi):=\sum_{p\le x}\chi(p)\log p
=\delta_\chi x+E_\chi(x),
\qquad
|E_\chi(x)|\le C\sqrt x\,\log^2(2qx).
\tag{2}
\]

Here \(\delta_\chi=1\) for the principal character and zero otherwise.
Imprimitive characters are handled by their primitive inducers.
Montgomery--Vaughan, *Multiplicative Number Theory I*, Theorem 13.7,
printed page 425, gives the sharper logarithmic factor
\(\log x\log(qx)\); (2) is a convenient weaker form. See also
[the lift note][lift], Section 6, for this consequence.

The conductor uniformity in (2) comes through GRH and that classical
estimate. It is not obtained by interchanging a fixed-test convergence
limit directly with a growing collection of tests or moduli.

## 2. Retained determinant and exact cost decomposition

Keep the original family and normalization from
[CONTENT_RECOVERY_RATE.md][content], Sections 1--5. In particular,

\[
q_K=\prod_{\substack{11<p\le\lfloor\sqrt{\log K}\rfloor\\p\ {\rm prime}}}p,
\qquad
Z_K=\frac{K}{q_K(\log K)^2},
\qquad
a_K=\frac{Z_K}{K},\qquad b=\frac15.
\tag{3}
\]

The original selector gives \(q_K=K^{o(1)}\), so
\(Z_K=K^{1-o(1)}\to\infty\) and \(a_K\to0\).
All filter primes \(p\mid q_K\) lie below \(Z_K\) eventually.

Let \(\Delta_K\) be the actual rational moment determinant, and

\[
F_K=\frac{\Delta_K}{|\operatorname{lc}\Delta_K|},
\qquad
c_K(p)=v_p(\operatorname{lc}\Delta_K)-\gamma_p(\Delta_K)\ge0,
\]

\[
L_K=\prod_p p^{c_K(p)},\qquad Q_K=L_KF_K\in\mathbb Z[X].
\tag{4}
\]

Here \(\gamma_p\) is the minimum coefficient valuation. The retained
primitive normalization gives
\(Q_K(\xi)>0\) and \(\deg Q_K\le K\), where \(\xi=\zeta(7)\).
No coefficient-content estimate is implicit in these facts.

Write

\[
R_K=\sum_{p\mid q_K}v_p(\operatorname{lc}\Delta_K)\log p,
\qquad
\Gamma_K=\sum_{p\mid q_K}\gamma_p(\Delta_K)\log p,
\qquad
\eta_K=\Gamma_K/R_K.
\]

For all sufficiently large \(K\), the retained estimates are

\[
R_K=\alpha K^2\ell_K+O(K^2),
\qquad
\alpha=\frac{333}{800},\qquad \ell_K=\log\log K,
\qquad
\eta_K\le1.
\tag{5}
\]

The value \(\eta_K\) can be negative; it is not a probability.
The exact filter contribution is \(R_K(1-\eta_K)\).

Let

\[
M_K=\sum_{Z_K<p\le K/5}c_K(p)\log p,
\qquad
C_K^{\mathrm{small}}=\log L_{\mathrm{small}}(K).
\]

The proved nonfilter reduction supplies the exact eventual split

\[
C_K^{\mathrm{small}}
=R_K(1-\eta_K)+M_K+\mathcal E_K,
\qquad
0\le\mathcal E_K\le\frac{100K^2}{\log K}.
\tag{6}
\]

On any cofinal set where \(\ell_K(1-\eta_K)\) is bounded, this implies

\[
\frac{C_K^{\mathrm{small}}}{K^2}
=\alpha\ell_K(1-\eta_K)+\frac{M_K}{K^2}+o(1).
\tag{7}
\]

The boundedness qualification follows from the error
\(O(1-\eta_K)\) in substituting (5). It is retained explicitly below.

The established energy and large-prime bounds leave

\[
A_0=\frac{25493}{72000}.
\tag{8}
\]

More precisely, their separate upper limits are at most
\(-13/4\) for \(\log F_K(\xi)/K^2\) and
\(208507/72000\) for the large-prime cost divided by \(K^2\).
Their sum is \(-A_0\). These are the retained paper bounds cited in
[the content note][content], Section 6, and
[the square-budget note][energy].

## 3. Abel estimate with a moving lower endpoint

The following estimate is the new analytic extension.
Let \(K\) be sufficiently large, put \(Z=Z_K\), \(U=K/5\), and
fix a character modulo \(q_K\). For \(Z\le t\le U\), (2) gives

\[
\left|E_\chi(t)-E_\chi(Z)\right|
\le2C\sqrt K\,\log^2(2q_KK).
\tag{9}
\]

This uses only \(2\le Z\le t\le K/5\). It has no factor depending
on \(K/Z\).

For a complex function \(f\) on \([a_K,b]\), use the endpoint norm

\[
\|f\|_{\mathrm{BV},b}
:=|f(b)|+\operatorname{Var}_{[a_K,b]}f.
\tag{10}
\]

We use either continuous functions of bounded variation, or finite
step functions with a declared half-open convention as specified
below. Then

\[
\boxed{
\left|
\frac1K\sum_{Z_K<p\le K/5}f(p/K)\chi(p)\log p
-\delta_\chi\int_{a_K}^{1/5}f(x)\,dx
\right|
\le
\frac{2C\log^2(2q_KK)}{\sqrt K}
\|f\|_{\mathrm{BV},b}.
}
\tag{11}
\]

### Continuous bounded-variation profiles

Set
\(\mathcal R_\chi(x)=E_\chi(Kx)-E_\chi(Z_K)\), so
\(\mathcal R_\chi(a_K)=0\). Integration by parts for the corrected
prime-counting measure gives the unnormalized error

\[
f(b)\mathcal R_\chi(b)
-\int_{a_K}^b\mathcal R_\chi(x)\,df(x).
\]

The absolute value is bounded by
\(\|\mathcal R_\chi\|_\infty
(|f(b)|+\operatorname{Var}f)\).
Apply (9) and divide by \(K\). Continuity of \(f\) avoids any
ambiguity about its value at a prime atom.

### Half-open finite step profiles

Take a partition
\(a_K=x_0<x_1<\cdots<x_m=b\), and let
\(f(x)=v_i\) on \((x_{i-1},x_i]\). Set \(f(a_K)=v_1\).
In particular \(f(b)=v_m\); a prime at a partition endpoint is
assigned to the interval on its left.

The prime sum is exactly

\[
\sum_{i=1}^m v_i
\left[\theta(Kx_i,\chi)-\theta(Kx_{i-1},\chi)\right].
\]

Writing \(\mathcal R_i=E_\chi(Kx_i)-E_\chi(Z_K)\), its corrected
error is exactly

\[
v_m\mathcal R_m+
\sum_{i=1}^{m-1}(v_i-v_{i+1})\mathcal R_i.
\tag{12}
\]

Its absolute value has the bound in (11), because the variation
is \(\sum_{i<m}|v_{i+1}-v_i|\). Thus no prime at a step boundary is
dropped or given an approximate weight. A finite sum of such profiles
uses their common partition. The same argument applies after adding
a continuous bounded-variation component.

The endpoint norm is useful for the next Hilbert-space estimate.
Using \(\|f\|_\infty+\operatorname{Var}f\) would also prove (11), but
converting that larger norm to an endpoint vector norm introduces
an additional variation term.

## 4. Character specialization of the actual moving cost

Let \(G_K=(\mathbb Z/q_K\mathbb Z)^\times\). Suppose an arithmetic
argument supplies a real nonnegative profile
\[
\Phi_K:[a_K,1/5]\times G_K\longrightarrow\mathbb R_{\ge0}
\]
with the stated regularity in \(x\) and the actual prime-by-prime bound

\[
\boxed{
\frac{c_K(p)}K
\le\Phi_K(p/K,p\bmod q_K)
\quad (Z_K<p\le K/5).
}
\tag{13}
\]

Every prime in this band is a unit modulo \(q_K\) eventually.
The endpoint convention in Section 3 is part of (13) if the profile
has steps.

Expand in all characters of \(G_K\):

\[
\widehat\Phi_{\chi,K}(x)
=\frac1{\varphi(q_K)}
\sum_{u\in G_K}\Phi_K(x,u)\overline{\chi(u)},
\qquad
\Phi_K(x,u)=\sum_\chi\widehat\Phi_{\chi,K}(x)\chi(u).
\tag{14}
\]

Define the endpoint Fourier--BV complexity and principal mean by

\[
\mathcal C_K=
\sum_\chi\left(
|\widehat\Phi_{\chi,K}(1/5)|
+\operatorname{Var}_{[a_K,1/5]}\widehat\Phi_{\chi,K}
\right),
\tag{15}
\]

\[
I_K=\int_{a_K}^{1/5}\widehat\Phi_{\chi_0,K}(x)\,dx
=\int_{a_K}^{1/5}
\frac1{\varphi(q_K)}\sum_{u\in G_K}\Phi_K(x,u)\,dx.
\tag{16}
\]

Apply (11) to every Fourier coefficient, sum the absolute errors,
and use (13). This proves

\[
\boxed{
\frac{M_K}{K^2}
\le I_K+
\frac{2C\,\mathcal C_K\log^2(2q_KK)}{\sqrt K}.
}
\tag{17}
\]

The bound holds over the entire moving band, despite \(a_K\to0\).
There is no inverse-\(a_K\) loss. Any increasing oscillation or
number of steps is accounted for by \(\mathcal C_K\) itself.

In particular, the analytic error is \(o(1)\) if

\[
\boxed{
\mathcal C_K=o\!\left(
\frac{\sqrt K}{\log^2(2q_KK)}
\right).
}
\tag{18}
\]

The principal mean \(I_K\) remains in (17). Character cancellation
controls the error around it; it does not set that nonnegative mean
to zero.

## 5. Hilbert and Parseval control of profile complexity

Put \(m=|G_K|=\varphi(q_K)\), and equip functions on \(G_K\) with
the normalized norm

\[
\|v\|_{2,G_K}
=\left(\frac1m\sum_{u\in G_K}|v(u)|^2\right)^{1/2}.
\]

For the vector-valued path \(x\mapsto\Phi_K(x,\cdot)\), let

\[
\operatorname{Var}_2(\Phi_K)=
\sup_{\mathcal P}
\sum_i\|\Phi_K(x_i,\cdot)-\Phi_K(x_{i-1},\cdot)\|_{2,G_K},
\]

\[
\mathcal V_2(\Phi_K)
=\|\Phi_K(1/5,\cdot)\|_{2,G_K}
+\operatorname{Var}_2(\Phi_K).
\tag{19}
\]

Normalized finite-group Parseval is
\(\sum_\chi|\widehat v(\chi)|^2=\|v\|_{2,G_K}^2\).
Cauchy--Schwarz therefore bounds the sum of endpoint moduli by
\(\sqrt m\,\|\Phi_K(1/5,\cdot)\|_{2,G_K}\).
For variations, take a common refinement of the finitely many
partitions used for the character coordinates. At each increment,
the same inequality gives

\[
\sum_\chi|\Delta\widehat\Phi_{\chi,K}|
\le\sqrt m\,\|\Delta\Phi_K\|_{2,G_K}.
\]

Taking suprema of refined partition sums proves

\[
\boxed{
\mathcal C_K\le
\sqrt{\varphi(q_K)}\,\mathcal V_2(\Phi_K).
}
\tag{20}
\]

The endpoint definition in (15) makes the coefficient of vector
variation exactly one. For the larger complexity using the supremum
norm of every character coefficient, the corresponding bound is
\(\sqrt m(\|\Phi_K(b)\|_{2,G_K}+2\operatorname{Var}_2\Phi_K)\).

Since \(q_K=K^{o(1)}\), the condition
\(\mathcal V_2(\Phi_K)=K^{o(1)}\) is sufficient for (18).

### Profiles built from residue subsets

Suppose

\[
\Phi_K(x,u)=\sum_{\lambda=1}^{m_K^{\rm prof}}
f_{\lambda,K}(x)\,\mathbf1_{S_{\lambda,K}}(u),
\qquad S_{\lambda,K}\subseteq G_K,
\tag{21}
\]

with continuous BV or declared half-open step scalar profiles.
Parseval applied to \(\mathbf1_S\) gives

\[
\sum_\chi
\left|\widehat{\mathbf1_S}(\chi)\right|
\le\sqrt{|S|}.
\]

The triangle inequality for endpoint values and variation now yields

\[
\boxed{
\mathcal C_K\le
\sum_{\lambda=1}^{m_K^{\rm prof}}
\left(
|f_{\lambda,K}(1/5)|
+\operatorname{Var}f_{\lambda,K}
\right)\sqrt{|S_{\lambda,K}|}.
}
\tag{22}
\]

One can replace the endpoint modulus by
\(\|f_{\lambda,K}\|_\infty\) for a weaker bound.
The factor is \(\sqrt{|S_{\lambda,K}|}\), not an automatic factor
\(\varphi(q_K)\) for every residue subset.

These are complexity bounds for a supplied arithmetic profile.
They do not construct the prime-valuation majorant in (13).

### A finite rational profile interface

An explicit input packet at index K can consist of finitely many tuples

\[
(\lambda_j,r_j,s_j,S_j),\qquad
\lambda_j\in\mathbb Q_{\ge0},\quad
0\le r_j<s_j\le1/5,\quad r_j,s_j\in\mathbb Q,
\quad S_j\subseteq G_K.
\tag{P1}
\]

On \((a_K,1/5]\), define

\[
\Phi_K(x,u)=\sum_j\lambda_j
\mathbf1_{(r_j,s_j]}(x)\mathbf1_{S_j}(u).
\tag{P2}
\]

At \(a_K\), set the value to the right limit. The prime at \(Z_K\),
if any, is excluded from the band, so this endpoint assignment changes
neither the target sum nor the integral. The remaining step boundaries
retain the left-interval convention of Section 3.

Nonnegative heights give the exact rational upper integral

\[
\boxed{
I_K\le v_K^{\rm packet}
:=\sum_j\lambda_j(s_j-r_j)\frac{|S_j|}{\varphi(q_K)}
\in\mathbb Q_{\ge0}.
}
\tag{P3}
\]

The clipping at \(a_K\) only decreases each interval's length. Each
restricted scalar indicator has endpoint-BV norm at most two, and
the lower-endpoint assignment adds no jump. Equation (22) therefore
gives

\[
\boxed{
\mathcal C_K\le2\sum_j\lambda_j\sqrt{|S_j|}.
}
\tag{P4}
\]

For a wholly rational finite bound on the complexity, include integers
\(H_j\ge0\) with \(H_j^2\ge|S_j|\). Then
\(\mathcal C_K\le T_K:=2\sum_j\lambda_jH_j\in\mathbb Q_{\ge0}\).
The associated moving-cost inequality is

\[
\frac{M_K}{K^2}\le v_K^{\rm packet}
+\frac{2C T_K\log^2(2q_KK)}{\sqrt K}.
\tag{P5}
\]

This is a finite rational interface for the profile side of a candidate
witness. Its prime-by-prime domination assertion (13) is still a
required arithmetic certificate. A packet at a single K does not
establish a cofinal supply. To use the next section, these packets
must be supplied on one unbounded set with the required complexity,
rational upper mean bound, and filter-content rate. The eventual
rational sign test is the final step after those providers are proved.

## 6. Conditional receiver for a negative witness margin

Let \(\mathcal S\subseteq\mathbb N\) be one unbounded set of indices.
All limits in this section are along \(K\in\mathcal S\).
Suppose the following data are proved for the actual retained family:

1. The full AHVRPNT input and its existing on-paper lift, so (2) holds.
2. A finite rational \(u\ge0\) such that
   \[
   \limsup_{K\in\mathcal S}
   \ell_K(1-\eta_K)\le u.
   \tag{23}
   \]
3. Actual moving-band profiles satisfying (13), with the endpoint
   convention and complexity condition (18).
4. A finite rational \(v\ge0\) such that
   \[
   \limsup_{K\in\mathcal S} I_K\le v.
   \tag{24}
   \]

Then (17) gives
\(\limsup M_K/K^2\le v\).
Condition (23) makes \(\ell_K(1-\eta_K)\) bounded on the same
indices, so the \(o(1)\) assertion (7) applies. Consequently

\[
\limsup_{K\in\mathcal S}
\frac{\log L_{\mathrm{small}}(K)}{K^2}
\le\frac{333}{800}u+v.
\tag{25}
\]

Combining this with the retained energy and large-prime bounds yields

\[
\boxed{
\limsup_{K\in\mathcal S}
\frac{\log Q_K(\xi)}{K^2}
\le
-\frac{25493}{72000}
+\frac{333}{800}u+v.
}
\tag{26}
\]

No separate favorable subsequences are being combined: the filter
rate, moving profile, mean bound, and complexity condition all hold
on the same \(\mathcal S\).

Define the rational scalar

\[
\boxed{
\mathcal W(u,v)
=\frac{333}{800}u+v-\frac{25493}{72000}.
}
\tag{27}
\]

If the supplied arithmetic data establish
\(\mathcal W(u,v)<0\), choose
\(c=-\mathcal W(u,v)/2>0\).
Equation (26) then gives, eventually on \(\mathcal S\),

\[
0<Q_K(\xi)\le e^{-cK^2},
\qquad
Q_K\in\mathbb Z[X],\qquad \deg Q_K\le K.
\tag{28}
\]

If \(\xi=A/B\), \(A\in\mathbb Z\), \(B\in\mathbb N_{>0}\), and
\(h_K=\deg Q_K\), then

\[
B^{h_K}Q_K(A/B)\in\mathbb Z_{>0}.
\]

For a sufficiently large \(K\in\mathcal S\), (28) would give

\[
0<B^{h_K}Q_K(A/B)
\le \exp(K\log B-cK^2)<1,
\]

a contradiction. Thus the stated providers and negative scalar
margin would prove irrationality by the degree--denominator lattice
argument.

This is a conditional theorem. No pair \(u,v\) meeting (23)--(24)
and (27) for the actual family has been supplied by this note.
In particular, the filter-content estimate is a separate arithmetic
input, not a conclusion of characterwise prime cancellation.

## 7. The available coarse profile has good complexity but fails the margin

The established nonfilter bound is

\[
c_K(p)\log p\le100Kq_K\log K
\qquad(p\nmid q_K,\ p\le K).
\tag{29}
\]

It gives the valid residue-independent moving-band profile

\[
\Phi_K^{\mathrm{coarse}}(x,u)
=\frac{100q_K\log K}{\log(Kx)},
\qquad a_K\le x\le1/5.
\tag{30}
\]

Only its principal Fourier coefficient is nonzero.
The scalar function is positive and decreasing. Therefore its
endpoint-BV complexity is exactly

\[
\mathcal C_K^{\mathrm{coarse}}
=\frac{100q_K\log K}{\log Z_K}
\sim100q_K=K^{o(1)}.
\tag{31}
\]

This profile satisfies the analytic complexity requirement.
There is no remaining difficulty from the shrinking left endpoint
when applying (17) to it.

However,

\[
\log Z_K=\log K-\log q_K-2\log\log K\sim\log K.
\]

Uniformly for \(x\in[a_K,1/5]\),
\(\log(Kx)/\log K\to1\), because
\(|\log x|\le\log q_K+2\log\log K=o(\log K)\) eventually.
Also \(a_K\to0\). Its principal integral consequently satisfies

\[
\boxed{
I_K^{\mathrm{coarse}}
=100q_K\int_{a_K}^{1/5}
\frac{\log K}{\log(Kx)}\,dx
\sim20q_K.
}
\tag{32}
\]

The filter product \(q_K\) tends to infinity, so this upper envelope
cannot provide a finite \(v\) below the witness allowance.
This identifies the remaining issue precisely: an improved
arithmetic majorant is needed, not merely a stronger estimate for
the Fourier error of the current coarse one.

Equation (32) is a statement about that particular upper profile.
It is not a lower bound for the actual moving cost \(M_K/K^2\), and
does not prove that the retained determinant family fails.

## 8. An elementary moving-band profile and its capped refinement

This subsection is a static paper derivation for the actual retained
determinant. It requires no additional determinant-content hypothesis.
It improves the available moving-band upper profile, but its principal
integral still grows and therefore does not supply a closure budget.

### A finite bound independent of the sieve modulus

Fix a positive integer \(K\), and retain the actual selector. Write

\[
N_0=\left\lfloor\frac{3K}{40}\right\rfloor,\qquad
\ell=K-N_0,\qquad q=q_K,\qquad r=6q,
\]

\[
A=\{a:1\le a\le N_0,\ q\mid a\},\qquad
J=\{j:N_0<j\le K,\ \gcd(j,q)>1\},
\]

\[
d=r|A|=6q\lfloor N_0/q\rfloor\le6N_0,
\qquad h=|J|\le\ell.
\]

Take a prime \(p>7\) with \(p^2>2K\). Put

\[
W(t)=\prod_{a\in A}(t+a^2)^r,\qquad
D(t)=\prod_{j\in J}(t+j^2),\qquad
l_j(t)=D(t)/(t+j^2),
\]

and use the pole-basis matrix

\[
\mathcal B(X)_{j,k}
=\mu_X\!\left(\frac{W(t)l_j(t)l_k(t)}{D(t)}\right).
\]

The \(l_j\) form a rational basis of the polynomials of degree less
than \(h\): evaluating a linear relation at \(-j^2\) isolates its
\(j\)-th coefficient, since \(l_j(-j^2)\ne0\). Thus
\(\det\mathcal B\) differs from the original moment determinant
\(\Delta_K\) by a nonzero rational square. Multiplication by a
nonzero rational constant changes leading-coefficient valuation and
minimum coefficient valuation by the same amount. Consequently

\[
c_K(p)=v_p(\operatorname{lc}\det\mathcal B)
       -\gamma_p(\det\mathcal B).
\tag{R1}
\]

For every \(e\ge0\), the actual polynomial moment is

\[
\mu_{\rm poly}(t^e)
=(-1)^e B_{2e+2}
\frac{(2e+3)(2e+4)(2e+5)(2e+6)(2e+7)}{720}.
\]

Von Staudt--Clausen gives \(v_p(B_{2e+2})\ge-1\).
Since \(p>7\), \(720\) is a \(p\)-adic unit. Hence the moment of
every integer polynomial has valuation at least \(-1\).

For \(j\ne k\), the rational argument in \(\mathcal B_{j,k}\)
is the integer polynomial
\(WD/((t+j^2)(t+k^2))\). For a diagonal entry, divide the integer
polynomial \(N_j=Wl_j\) by the monic polynomial \(t+j^2\):

\[
N_j(t)=(t+j^2)R_j(t)+N_j(-j^2),\qquad R_j\in\mathbb Z[t].
\]

The actual diagonal is therefore

\[
\mathcal B_{j,j}(X)
=\mu_{\rm poly}(R_j)
+N_j(-j^2)
 \left[j^6(X-H_j^{(7)})+\frac1{2j}-\frac16\right].
\]

Because \(p^2>K\), every integer \(1\le n\le j\le K\)
has \(v_p(n)\le1\). Thus \(v_p(H_j^{(7)})\ge-7\),
and every coefficient of every affine entry of \(\mathcal B\)
has valuation at least \(-7\). The determinant expansion gives

\[
\gamma_p(\det\mathcal B)\ge-7h.
\tag{R2}
\]

The \(X\)-coefficient matrix is diagonal, with entries
\(j^6W(-j^2)l_j(-j^2)\ne0\). Therefore

\[
v_p(\operatorname{lc}\det\mathcal B)
=6\sum_{j\in J}v_p(j)
+r\sum_{a\in A,j\in J}\bigl[v_p(j-a)+v_p(j+a)\bigr]
+\sum_{j\in J}\sum_{k\in J\setminus\{j\}}
 \bigl[v_p(k-j)+v_p(k+j)\bigr].
\tag{R3}
\]

Each nonzero linear factor in (R3) has absolute value at most
\(2K\), so its valuation is either zero or one. Set
\(T=\lceil\ell/p\rceil\). Each residue class modulo \(p\)
contains at most \(T\) integers in the interval
\(\{N_0+1,\ldots,K\}\).

For each fixed \(a\), the two classes \(j\equiv\pm a\pmod p\)
therefore contribute at most \(2T\). For fixed \(j\), the class
\(k\equiv j\pmod p\) contributes at most \(T-1\), because the
term \(k=j\) is removed. The class \(k\equiv-j\pmod p\)
contributes at most \(T\). These estimates remain valid if the
two classes coincide. Finally,
\(\sum_{j\in J}v_p(j)\le\lfloor K/p\rfloor\). Hence

\[
v_p(\operatorname{lc}\det\mathcal B)
\le2(d+h)\lceil\ell/p\rceil-h+6\lfloor K/p\rfloor.
\]

Combining this with (R1)--(R2) proves the exact finite estimate

\[
\boxed{
c_K(p)\le
2(d+h)\lceil\ell/p\rceil+6h+6\lfloor K/p\rfloor.
}
\tag{R4}
\]

The estimate holds for every prime satisfying the stated size
conditions; it does not require \(p\nmid q\). Its use below is on
the moving nonfilter band, where those conditions hold eventually.

### An explicit continuous profile

Put \(x=p/K\). The elementary bounds
\(\lceil y\rceil\le y+1\) and \(\lfloor y\rfloor\le y\)
turn (R4) into

\[
\frac{c_K(p)}K
\le\frac{2(d+h)\ell/K^2+6/K}{x}
  +\frac{2(d+h)+6h}{K}.
\tag{R5}
\]

Write \(s=N_0/K\in[0,3/40]\). Since \(d\le6N_0\)
and \(h\le K-N_0\),

\[
\frac{2(d+h)\ell}{K^2}
\le2(1+5s)(1-s)\le\frac{407}{160},
\]

\[
\frac{2(d+h)+6h}{K}\le8+4s\le\frac{83}{10}.
\]

The first quadratic is increasing on \([0,3/40]\), as its
derivative is \(8-20s>0\). Define

\[
\mathsf A_K=\frac{407}{160}+\frac6K,
\qquad \mathsf B=\frac{83}{10}.
\]

Thus the residue-independent continuous majorant

\[
\boxed{
\Phi_K^{\rm rough}(x,u)=\frac{\mathsf A_K}{x}+\mathsf B
}
\tag{R6}
\]

is valid on the entire moving band for all sufficiently large \(K\).
This is a proved arithmetic upper bound, not a conjectured profile.
Its direct integral grows like
\(\frac{407}{160}(\log q_K+2\log\log K)\).

### Capping by the existing nonfilter estimate

Let

\[
a_K=\frac1{q_K(\log K)^2},\qquad b=\frac15,
\qquad
P_K=\frac{100q_K\log K}{\log Z_K}.
\]

The already proved nonfilter estimate
\(c_K(p)\log p\le100Kq_K\log K\) gives
\(c_K(p)/K\le P_K\) throughout the moving band. Therefore

\[
\boxed{
\Phi_K^{\rm hybrid}(x,u)
=\min\!\left(P_K,\frac{\mathsf A_K}{x}+\mathsf B\right)
}
\tag{R7}
\]

is another valid profile. It is continuous, nonnegative,
nonincreasing, and independent of the residue \(u\).

Since \(q_K=K^{o(1)}\to\infty\), one has

\[
P_K/q_K\to100,
\qquad
x_{0,K}:=\frac{\mathsf A_K}{P_K-\mathsf B}
\sim\frac{407}{16000q_K}.
\]

Consequently \(a_K<x_{0,K}<1/5\) eventually. The profile equals
\(P_K\) on \([a_K,x_{0,K}]\) and the expression in (R6)
on \([x_{0,K},1/5]\). Its endpoint-BV norm is exactly

\[
\mathcal C_K^{\rm hybrid}
=\Phi_K^{\rm hybrid}(a_K)=P_K=K^{o(1)}.
\tag{R8}
\]

Only its principal Fourier coefficient is nonzero. Its principal
integral can be computed exactly by the two intervals:

\[
\begin{aligned}
I_K^{\rm hybrid}
&=P_K(x_{0,K}-a_K)
  +\mathsf A_K\log\frac{1/5}{x_{0,K}}
  +\mathsf B(1/5-x_{0,K})\\
&=\boxed{
\mathsf A_K+\frac{\mathsf B}{5}-P_Ka_K
+\mathsf A_K\log\!\left(
 \frac{P_K-\mathsf B}{5\mathsf A_K}\right)}.
\end{aligned}
\tag{R9}
\]

Here \(P_Ka_K=100/(\log K\log Z_K)\to0\).
It follows that

\[
\boxed{
I_K^{\rm hybrid}=\frac{407}{160}\log q_K+O(1).
}
\tag{R10}
\]

More precisely, the bounded remainder tends to
\(407/160+83/50+(407/160)\log(3200/407)\).
The extra \(2\log\log K\) loss of the uncapped profile has
disappeared.

Under the standing full-AHVRPNT input and its existing on-paper
GRH lift, the moving-endpoint Abel theorem applies to (R7):

\[
\frac{M_K}{K^2}
\le I_K^{\rm hybrid}
+O\!\left(
 \frac{P_K\log^2(2q_KK)}{\sqrt K}\right)
=I_K^{\rm hybrid}+o(1).
\tag{R11}
\]

These constructed profiles are residue-independent, so this application
uses only the principal character. No nonprincipal character information
is used in (R11). The general Fourier window theorem remains available
for future residue-dependent valuation profiles.

This improves the previous available upper profile, whose mean
was asymptotic to \(20q_K\), to logarithmic growth in \(q_K\).
Since \(q_K\to\infty\), (R10) still cannot give a finite
principal-mean allowance for the negative-margin receiver.
This is a limitation of the proved upper envelope. It is not a
lower bound on the actual cost \(M_K/K^2\), and it does not prove
that the actual family fails to admit a sufficiently small profile.

### Provenance

The selector, actual moments, pole-basis matrix, and normalization
are those in
[CONTENT_RECOVERY_RATE.md](https://github.com/randogelist/attack-on-stokes/blob/e7f610589afbd54d95cec3effcee811809cf298d/attack-on-zeta-odd/Zeta7Spine/CONTENT_RECOVERY_RATE.md)
and the cited
[nonfilter arithmetic note](https://github.com/randogelist/attack-on-stokes/blob/b99a5609705b29ed1a51ceeec735892ad420c31e/Irrationality-snipa/ZETA7_NONFILTER_COST_AND_POLE_RENORMALIZATION.txt).
The finite bound (R4), explicit constants (R6), and hybrid calculation
(R7)--(R10) are derived above. Only the transfer (R11) invokes the
standing full-AHVRPNT/GRH input. No numerical experiment, Lean
execution, runtime result, or cofinal witness supply is claimed.

## 9. Relationship to the fixed one-pole seeds and MMSM

The fixed one-pole seed map in *ONE_POLE_WIDTH_AND_SEEDS.md* remains
unchanged. Its rational endpoints, exact zero-valued endpoint
witness packets, width-loss probability law, and terminating
rational inverse-CDF map were derived from the Hermite moment
identity and fixed-family positivity. Those finite constructions
did not require AHVRPNT.

The specialization here gives AHVRPNT a distinct role: it transfers
a proved arithmetic valuation profile into a bound for the moving
prime contribution of the original growing determinant family.
Together with a proved filter-content rate, it would make the
negative scalar (27) available. Neither of those arithmetic
providers is replaced by the one-pole shrinking-width theorem.

In particular, this note proves no growth estimate for the
one-pole reduced-endpoint ratio \((b+d)/(bc-ad)\).
The one-pole content/resultant formulas remain an explicit
arithmetic problem if that route is pursued instead.

No earlier MMSM measure is identified with the character profiles,
the Hermite measure, or the new width-loss law by this argument.
Parseval in Section 5 is the ordinary finite character
orthogonality identity with its stated normalized Hilbert norm.
Any further project-measure identification requires its own proof.

## 10. Finite prime-energy checkpoint

This second specialization gives a quantitative result at the actual
zeta-seven phase. Its input is the already available exclusion of small
rational denominators, and its output is a uniform prime-energy ceiling.
It does not improve the denominator exclusion or prove irrationality.

Put \(e(t)=\exp(2\pi it)\) and, for \(X\ge2\), define

\[
\psi(X)=\sum_{n\le X}\Lambda(n),\qquad
S_h(X;x)=\sum_{n\le X}\Lambda(n)e(hnx),
\]

\[
\rho_X(x)=\sum_{h\ge1}\frac1{\zeta(2)h^2}
\left|\frac{S_h(X;x)}{\psi(X)}\right|^2.
\tag{F1}
\]

The same AHVR-to-GRH route supplies an absolute constant \(C\ge0\) with

\[
|\psi(t,\chi)-\delta_\chi t|
\le C\sqrt t\,\log^2(2rt)
\quad(t\ge2,\ \chi\bmod r).
\tag{F2}
\]

Here (F2), including its uniformity in the modulus, is the prime-power
version of Montgomery--Vaughan, Theorem 13.7. Its constant can be enlarged
to cover both the theta and psi estimates. A numerical enclosure for
that constant is not supplied in this note.

### A rational target interval and its separation margin

Set

\[
S_5=\sum_{n=1}^{5}\frac1{n^7},\qquad
I_*=[S_5,S_5+2/93750],\qquad
\gamma=\frac5{119\cdot49152}.
\tag{F3}
\]

The integral tail estimate gives
\(S_5<\zeta(7)<S_5+1/93750\), so \(\zeta(7)\in I_*\).
The comparisons

\[
\frac1{128}=\frac{960}{122880},\quad
\frac1{2187}>\frac{56}{122880},\quad
\frac1{16384}-\frac7{122880}=\frac1{245760},\quad
\frac1{78125}>\frac1{122880}
\]

give

\[
S_5-\frac{121}{120}>\frac1{245760}>\gamma.
\tag{F4}
\]

For the other endpoint,

\[
S_5+\frac2{93750}
<1+\frac{384+23+3+1+2}{49152}
=1+\frac{413}{49152},
\]

and therefore

\[
\frac{120}{119}-(S_5+2/93750)
>\frac1{119}-\frac{413}{49152}
=\gamma.
\tag{F5}
\]

The two enclosing fractions satisfy
\(120\cdot120-121\cdot119=1\). If \(p/q\) lies strictly
between them, then the positive integers
\(m=120q-119p\), \(n=120p-121q\) satisfy
\(q=120m+119n\ge239\). Thus every point of \(I_*\) is
at distance strictly greater than \(\gamma\) from every rational
whose reduced denominator is at most 238. This is a finite rational
calculation; its proof does not use AHVR.

### Quantitative inverse estimate with an explicit error envelope

Let

\[
A_C=64(C+2),\qquad
a_X=A_CX^{-1/6}\log^2(2X).
\tag{F6}
\]

We first justify this envelope. For a reduced rational \(a/r\), character
expansion on the unit group has coefficient sum in absolute value at
most \(\sqrt{\varphi(r)}\), by Parseval and Cauchy--Schwarz. The
principal coefficient is \(d_r=\mu(r)/\varphi(r)\). The terms at
prime powers not coprime to \(r\) total at most
\(\omega(r)\log t\le2\log^2(2rt)\). Consequently (F2) gives

\[
\left|\sum_{n\le t}\Lambda(n)e(an/r)-d_rt\right|
\le(C+2)\sqrt{rt}\log^2(2rt)
\quad(t\ge2).
\tag{F7}
\]

On \(0\le t<2\), the sum is zero and \(|d_rt|\le2\); this
is absorbed by the same upper envelope evaluated at any \(X\ge2\).
Partial summation for the phase \(a/r+\beta\) hence costs a factor
at most \(1+2\pi X|\beta|\).

Choose one shared Dirichlet approximation

\[
x=a/b+\beta,\qquad b\le Q=\lfloor X^{2/3}\rfloor,
\quad (a,b)=1,\quad |\beta|\le1/(bQ).
\]

At harmonic \(h\) the reduced denominator is
\(b_h=b/\gcd(b,h)\), with offset \(h\beta\). Applying (F7),
\(Q\ge X^{2/3}/2\), \(\log(2b_hX)\le2\log(2X)\), and
\(\pi<4\), gives

\[
\frac{S_h(X;x)}X=M_h+E_h,\qquad
M_h=\frac{\mu(b_h)}{\varphi(b_h)}
\int_0^1e(hX\beta t)\,dt,
\]

\[
|E_h|\le a_X\left(1+\frac h{\sqrt b}\right).
\tag{F8}
\]

For \(0<\varepsilon\le1\), put \(H=\lceil4/\varepsilon\rceil\).
The harmonic tail has weight at most \(\varepsilon/4\), and

\[
\left(\sum_{h\le H}\frac{|E_h|^2}{\zeta(2)h^2}\right)^{1/2}
\le\frac{4a_X}{\sqrt\varepsilon}.
\]

If \(a_X\le\varepsilon/32\), then (F2) with the principal character
modulo one also implies \(\psi(X)/X\ge3/4\). Thus
\(\rho_X(x)\ge\varepsilon\) forces the squared weighted norm of the
\(M_h\), \(h\le H\), to be at least \(\varepsilon/4\).
The two elementary bounds for the integral in (F8), namely 1 and,
when \(\beta\ne0\), \(1/(\pi hX|\beta|)\), then give

\[
\kappa(b):=\sum_{h\ge1}\frac1{\zeta(2)h^2}
\left|\frac{\mu(b_h)}{\varphi(b_h)}\right|^2
=\frac{2^{\omega(b)}}{b\varphi(b)}\ge\varepsilon/4,
\]

\[
|\beta|\le\frac2{\sqrt{15\varepsilon}\,X}.
\tag{F9}
\]

When \(\beta=0\), the distance conclusion is immediate and no division
by \(|\beta|\) is used.

The product identity for \(\kappa\) follows by summing the local
geometric series in \(v_p(h)\). Also
\(2p/(p-1)\le\sqrt p\) for \(p\ge7\), while the product of the
excess factors for \(p=2,3,5\) is \(\sqrt{30}\). Therefore

\[
\kappa(b)\le\frac{\sqrt{30}}{b^{3/2}},\qquad
b^3\le480/\varepsilon^2.
\tag{F10}
\]

This proves the inverse estimate from one common rational approximation
for all harmonics. No distributional limit at a moving rational phase
was substituted for a uniform estimate.

### Instantiation at epsilon = 1/168

For \(\varepsilon=1/168\), one has \(H=672\) and

\[
480\cdot168^2=13\,547\,520<239^3=13\,651\,919,
\qquad
\frac{4\cdot168}{15}=\frac{224}{5}<49.
\]

If \(\rho_X(x)\ge1/168\) and \(a_X\le1/5376\), the inverse
estimate therefore forces a rational with denominator at most 238
within distance strictly less than \(7/X\) of \(x\).
For \(x\in I_*\), this contradicts (F4)--(F5) as soon as
\(X\gamma>7\). We obtain the explicit conditional gate

\[
\boxed{
X\ge2,\quad
64(C+2)X^{-1/6}\log^2(2X)\le\frac1{5376},\quad
5X>7\cdot119\cdot49152
\ \Longrightarrow\
\sup_{x\in I_*}\rho_X(x)<\frac1{168}.
}
\tag{F11}
\]

The strict supremum conclusion follows from continuity of \(\rho_X\)
and compactness of \(I_*\): the defining series is uniformly convergent,
since each normalized exponential sum has absolute value at most one.
The gates eventually hold for each supplied finite constant \(C\).
They do not give a certified numerical cutoff until that constant has
an explicit bound.

In particular (F11) applies at \(x=\zeta(7)\). It also applies to the
original Euler-product midpoint seeds \(c_Y\), \(Y\ge5\): the established
Euler enclosure \([P_Y,P_Y+1/(6Y^6)]\) lies inside \(I_*\), since
\(P_Y>S_5\) and its upper endpoint is less than
\(\zeta(7)+1/93750<S_5+2/93750\).

This is a finite AHVR energy ceiling. Rational phases of sufficiently
large denominator also lie in \(I_*\), and the same ceiling applies to
them. To obtain irrationality by this energy route one still needs
arbitrarily small ceilings at the actual target, or equivalent
target-specific escape from every fixed finite set of rational
resonances. The finite denominator-238 input does not establish that
cofinal assertion.

## Sources and evidence boundary

The exact full-AHVR hypothesis, anchored paper lift, formal-provider
boundary, and classical uniform consequence are in
[AHVRPNT_ONLY_DIRICHLET_GRH_ANALYTIC_LIFT.txt][lift], Sections 1--6,
at revision 36de54fb83cbbd94f1c92353491af3eccffbdf5a.

The exact primitive normalization, \(\eta_K\), nonfilter split, rate
qualification, and allowance \(A_0\) are in
[CONTENT_RECOVERY_RATE.md][content], Sections 1--6, at revision
e7f610589afbd54d95cec3effcee811809cf298d.
The source path is under attack-on-zeta-odd/Zeta7Spine.
That note identifies the earlier retained arithmetic and energy
sources.

The primary classical prime estimate is
[Montgomery--Vaughan, *Multiplicative Number Theory I:
Classical Theory*, Theorem 13.7, printed page 425][mv].

The moving-endpoint Abel estimate, endpoint Parseval/BV estimates,
their common-cofinal-set combination, the new pole-basis arithmetic
bound, and the finite prime-energy checkpoint are proved in this note.
The main moving-window receiver, rational packet interface, and finite checkpoint received
independent mathematical reviews; the new arithmetic profile was
derived independently and checked symbolically during integration.
No Lean, Lake, kernel execution, numerical experiment, runtime
status query, native work result, or final certification is claimed.
No actual negative witness packet has been produced.

[lift]: https://github.com/randogelist/attack-on-stokes/blob/36de54fb83cbbd94f1c92353491af3eccffbdf5a/Irrationality-snipa/AHVRPNT_ONLY_DIRICHLET_GRH_ANALYTIC_LIFT.txt
[content]: https://github.com/randogelist/attack-on-stokes/blob/e7f610589afbd54d95cec3effcee811809cf298d/attack-on-zeta-odd/Zeta7Spine/CONTENT_RECOVERY_RATE.md
[energy]: https://github.com/randogelist/attack-on-stokes/blob/b99a5609705b29ed1a51ceeec735892ad420c31e/Irrationality-snipa/ZETA7_SQUARE_BUDGET_AND_HIGHER_PADIC_CONTENT.txt
[mv]: https://ndl.ethernet.edu.et/bitstream/123456789/23715/1/Hugh%20L.%20Montgomery.pdf#page=444
