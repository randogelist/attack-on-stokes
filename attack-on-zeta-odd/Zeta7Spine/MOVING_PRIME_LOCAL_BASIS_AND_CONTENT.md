# Moving-prime local bases and the content that remains to be recovered

Branch: main  
Target: B-Tier  
Date: 2026-12-06  
Evidence: symbolic paper derivation; no native verification is asserted.

This note proves two further facts for the actual retained determinant.
First, a monic polynomial basis and the exact full-functional
distribution law cancel the leading collision contribution in the
previous moving-prime bound. The resulting hybrid upper profile has
principal integral

\[
\left(\frac{333}{400}+o(1)\right)\log q_K+O(1),
\]

improving the previously proved coefficient \(407/160\).
Second, the AHVRPNT moving-window theorem evaluates the actual raw
leading-coefficient cost in that band:

\[
\sum_{Z_K<p\le K/5}
v_p(\operatorname{lc}\Delta_K)\log p
=
\left(\frac{333}{400}+o(1)\right)K^2\log q_K.
\]

The second statement is not a lower bound for the denominator cost.
It identifies the actual coefficient content that a bounded
moving-prime denominator budget would have to recover.
Neither result supplies that recovery or proves irrationality.

## 1. Objects and exact normalizations

Retain

\[
N=\left\lfloor\frac{3K}{40}\right\rfloor,\quad
\ell=K-N,\quad
q=q_K,\quad r=6q,
\]

\[
A=\{q,2q,\ldots,mq\},\quad m=\lfloor N/q\rfloor,\quad
J=\{N<j\le K:\gcd(j,q)>1\},
\]

\[
d=rm,\quad h=|J|,\quad g=\ell-h,
\]

\[
W(t)=\prod_{a\in A}(t+a^2)^r,\quad
D(t)=\prod_{j\in J}(t+j^2).
\]

Thus \(g\) counts the omitted upper-interval indices. The retained
selector gives

\[
\frac dK\longrightarrow\frac9{20},\qquad
\frac hK\longrightarrow\frac{37}{40},\qquad
\frac gK\longrightarrow0.
\tag{1}
\]

The actual rational moment matrix and determinant are

\[
G_K(X)_{i,j}
=\mu_X\!\left(\frac{W(t)t^{i+j}}{D(t)}\right),
\qquad
\Delta_K(X)=\det G_K(X),\qquad 0\le i,j<h.
\]

We use the existing exact formulas

\[
\mu_X(t^e)
=(-1)^eB_{2e+2}\frac{(2e+7)!}{720(2e+2)!},
\]

\[
\mu_X((t+j^2)^{-1})
=j^6(X-H_j^{(7)})+\frac1{2j}-\frac16,
\]

\[
|\operatorname{lc}\Delta_K|
=\prod_{j\in J}j^6
  \prod_{\substack{a\in A\\j\in J}}(j^2-a^2)^r.
\tag{2}
\]

With \(\gamma_p\) the minimum coefficient valuation,

\[
c_K(p)=v_p(\operatorname{lc}\Delta_K)-\gamma_p(\Delta_K)\ge0.
\tag{3}
\]

All changes of polynomial basis below are monic triangular changes
with determinant one. They leave \(\Delta_K\) itself unchanged.
An integral translation of \(X\) preserves \(\gamma_p\).
No alternative denominator normalization is introduced.

## 2. A full-functional local-disc estimate

Fix a prime \(p>7\) with \(p\nmid q\) and \(p^2>2K\).
Let

\[
M=\frac{p+1}{2},\qquad
A_p(t)=t\left(t^{(p-1)/2}-(-1)^{(p-1)/2}\right),
\]

\[
f_i(t)=t^{\,i\bmod M}A_p(t)^{n_i},
\qquad n_i=\lfloor i/M\rfloor,\qquad 0\le i<h.
\tag{4}
\]

Every \(f_i\) is monic of degree \(i\). For any nonzero residue
\(a\bmod p\), the polynomial
\(A_p(-(a+pz)^2)\) has all coefficients divisible by \(p\).
For \(a=0\), its coefficients are divisible by \(p^2\).
Therefore

\[
f_i(-(a+pz)^2)\in p^{n_i}\mathbb Z_p[z]
\quad(a\ne0),
\]

\[
f_i(-p^2z^2)\in p^{2n_i}\mathbb Z_p[z].
\tag{5}
\]

The additional factor \(t^{i\bmod M}\) only improves the zero-disc
bound.

Put

\[
U=2r\lfloor m/p\rfloor,\qquad
T=2\lceil\ell/p\rceil+7.
\tag{6}
\]

For each nonzero \(a\bmod p\), the numerator indices \(q,2q,\ldots,mq\)
in each of the two classes \(a,-a\bmod p\) number at least
\(\lfloor m/p\rfloor\). At the zero disc, each numerator index
divisible by \(p\) contributes two powers of \(p\).
Consequently

\[
W(-(a+pz)^2)\in p^U\mathbb Z_p[z]
\quad\text{for every }a\in\{0,\ldots,p-1\}.
\tag{7}
\]

For a nonzero residue \(a\), let

\[
m_a=\#\{j\in J:j\equiv a\text{ or }-a\pmod p\},
\qquad
m_0=\#\{j\in J:p\mid j\}.
\]

Since \(J\subseteq\{N+1,\ldots,K\}\),

\[
m_a\le2\lceil\ell/p\rceil,\qquad
m_0\le\lceil\ell/p\rceil.
\tag{8}
\]

We claim the actual rational-pole pairings satisfy

\[
\boxed{
\gamma_p\!\left(
\mu_X\!\left(\frac{Wf_if_j}{D}\right)\right)
\ge U+n_i+n_j-T.
}
\tag{9}
\]

### Proof retaining all harmonic terms

Use the full-functional identity from the nonfilter note,

\[
\mu_X(R)
=\frac1{720}I_X\!\left((z^7R(-z^2))^{(5)}\right).
\tag{10}
\]

Its exact distribution law has integral fixed point
\(\theta_p\in p^7\mathbb Z_p\). If \(X=\theta_p+Y\), it gives

\[
\mu_{\theta_p+Y}(R)
=\frac{p^{-6}}{720}
\sum_{a=0}^{p-1}
I_{\theta_p+p^7Y}
\left(\bigl[S(a+pz)\bigr]^{(5)}\right),
\qquad S(z)=z^7R(-z^2).
\tag{11}
\]

The factor \(p^{-6}\) comprises one distribution factor and five
chain-rule factors. The parameter in the local functional is
\(\theta_p+p^7Y\), not \(X\) held fixed.

For \(R=Wf_if_j/D\), equations (5)--(8) show that the coefficients
stripped from \(S(a+pz)\) have the following valuations:

\[
v_a\ge U+n_i+n_j-m_a\quad(a\ne0),
\]

\[
v_0\ge U+2n_i+2n_j+7-2m_0.
\tag{12}
\]

After these powers are stripped, the remaining function has an
integral Tate-analytic numerator, an integral analytic unit
denominator, and simple poles at integers

\[
u=\frac{\pm j-a}{p}\in\mathbb Z.
\]

Any two such local pole locations differ by a \(p\)-adic unit:
their nonzero difference has absolute value at most \(2K/p<p\).
Also \(|u|\le K/p+1<p\).
Partial fractions therefore decompose the stripped function into
an integral Tate-analytic part and simple principal parts with
integral coefficients. One can verify the analytic remainder by
successively dividing an analytic function vanishing at
\(u\in\mathbb Z_p\) by \(z-u\); the coefficient norm stays integral.

Five derivatives preserve integrality of the analytic coefficients.
The Bernoulli functional on that analytic part loses at most one
power of \(p\), since \(v_p(B_n)\ge-1\).
The fifth derivative of a simple principal part is an integral
multiple of \((z-u)^{-6}\). Its value under
\(I_{\theta_p+p^7Y}\) is coefficientwise integral:
the harmonic offset involves only integers of absolute value
strictly below \(p\), and \(\theta_p+p^7Y\) is integral.

Thus a local summand after (11) has coefficient valuation at least
\(v_a-7\). The nonzero discs give
\(U+n_i+n_j-m_a-7\); the zero disc gives
\(U+2n_i+2n_j-2m_0\). Equations (8) imply (9).
Finally, translating \(X\) by \(\theta_p\) preserves Gauss
valuation, because both the translation and its inverse have
integral binomial coefficient matrices.

This proof uses the actual sixth-pole values and the affine
distribution correction. It does not replace a diagonal rational
pairing by its polynomial part.

## 3. Finite content and denominator bounds

Taking determinants in the monic basis (4), equation (9) yields

\[
\boxed{
\gamma_p(\Delta_K)
\ge hU+2\sum_{i=0}^{h-1}\lfloor i/M\rfloor
-h\bigl(2\lceil\ell/p\rceil+7\bigr).
}
\tag{13}
\]

Define the actual numerator-root cost

\[
R_W(p)=\sum_{j\in J}v_p(W(-j^2)).
\]

Since \(p^2>K\), equation (2) gives
\(v_p(\operatorname{lc}\Delta_K)=R_W(p)+6m_0\).
The elementary bound

\[
2\sum_{i<h}\lfloor i/M\rfloor
\ge \frac{2h^2}{p+1}-3h
\]

and \(\lceil\ell/p\rceil\le\ell/p+1\) turn (13) into

\[
\boxed{
c_K(p)\le
R_W(p)-hU+
\frac{2hg}{p}
+\frac{2h^2}{p(p+1)}
+12h+6m_0.
}
\tag{14}
\]

The quantity \(R_W(p)-hU\) is nonnegative, by (7) evaluated at the
actual pole nodes. Equation (14) is a proved bound on the actual
denominator exponent.

The leading collision term proportional to \(h^2/p\) in the
previous pole-basis bound has canceled. What remains at order
\(K^2/p\) is the numerator-root cost and a term involving the
omitted-pole count \(g=o(K)\).

### A continuous profile and its principal integral

Counting each class \(j\equiv\pm a\bmod p\) in the upper interval,

\[
R_W(p)\le2d\lceil\ell/p\rceil.
\tag{15}
\]

Drop the nonnegative saving \(hU\), use \(m_0\le K/p\), and put
\(x=p/K\). Since \(2d+12h\le12K\), equations (14)--(15) give

\[
\frac{c_K(p)}K
\le
\frac{\mathsf A_K}{x}+12+\frac{2}{Kx^2},
\qquad
\mathsf A_K=
\frac{333}{400}+\frac{2hg}{K^2}+\frac6K.
\tag{16}
\]

Here \(2d\ell/K^2\le333/400\), because \(d\le6N\) and
\(N/K\le3/40\). By (1), \(\mathsf A_K\to333/400\).

Retain the proved nonfilter cap

\[
P_K=\frac{100q_K\log K}{\log Z_K},\qquad
a_K=\frac{Z_K}{K}=\frac1{q_K(\log K)^2}.
\]

The following is a valid continuous moving-band upper profile:

\[
\Phi_K^{\mathrm{basis}}(x)
=\min\left(P_K,\frac{\mathsf A_K}{x}+12\right)
+\frac2{Kx^2}.
\tag{17}
\]

Indeed, \(\min(P_K,A+E)\le\min(P_K,A)+E\).
The endpoint-BV complexity is at most

\[
P_K+\frac2{Ka_K^2}=K^{o(1)}.
\]

The last summand has integral at most
\(2/(Ka_K)=2q_K(\log K)^2/K=o(1)\).
The same exact capped-integral calculation as in the specialization
note now gives

\[
\boxed{
\int_{a_K}^{1/5}\Phi_K^{\mathrm{basis}}(x)\,dx
=\mathsf A_K\log q_K+O(1)
=\left(\frac{333}{400}+o(1)\right)\log q_K+O(1).
}
\tag{18}
\]

Thus the new proved bound improves the hybrid coefficient
\(407/160\) to \(333/400+o(1)\).
Its mean still grows. No bounded principal integral follows.

## 4. Exact selector counting for the remaining numerator term

There is a useful exact arithmetic description of the term that
survives (14). Set \(\beta_K=N/K\).
For \(0\le\beta\le3/40\), define the continuous trapezoid

\[
\mathcal L_\beta(v)=
\begin{cases}
v,&0\le v\le2\beta,\\
2\beta,&2\beta\le v\le1-\beta,\\
1+\beta-v,&1-\beta\le v\le1+\beta,\\
0,&\text{otherwise}.
\end{cases}
\tag{19}
\]

Its integral is

\[
\int_0^\infty\mathcal L_\beta(v)\,dv
=2\beta(1-\beta).
\tag{20}
\]

If \(p\nmid q\) and \(p^2>2K\), every nonzero \(j-a\) and \(j+a\)
has valuation zero or one. Writing either as \(kp\), one has

\[
\gcd(j,q)>1\quad\Longleftrightarrow\quad\gcd(k,q)>1,
\]

because \(q\mid a\) and \(p\nmid q\).
Both multipliers \(k\) are positive. Therefore the exact finite
count is

\[
\begin{aligned}
R_W(p)=r\sum_{\substack{k\ge1\\(k,q)>1}}
\bigl(&\#\{a\in A:N<a+kp\le K\}\\
&+\#\{a\in A:N<kp-a\le K\}\bigr).
\end{aligned}
\tag{21}
\]

The two scaled interval lengths add to
\(\mathcal L_{\beta_K}(kp/K)\). Counting multiples of \(q\)
in each interval differs from its length divided by \(q\)
by at most one. Since \(r/q=6\), equation (21) gives

\[
\boxed{
\frac{R_W(p)}K
=
\Psi_K(p/K)+O(q_K/p),
\qquad
\Psi_K(x)=
6\sum_{\substack{k\ge1\\(k,q_K)>1}}
\mathcal L_{\beta_K}(kx).
}
\tag{22}
\]

The absolute constant in the error can be taken as \(13\).
Only \(k\le(1+\beta_K)/x\) can contribute.
This keeps the exact selector condition on the integer multiplier.
It does not replace the nonunit selector by an assumed random
density or an MMSM law.

On \([a_K,1/5]\), the profile is a finite sum of
\(O(q_K(\log K)^2)\) continuous BV functions.
Each summand has bounded endpoint-BV norm, uniformly in \(k,K\).
Consequently

\[
\|\Psi_K\|_{\mathrm{endpoint\text{-}BV}}
=O(q_K(\log K)^2)=K^{o(1)}.
\tag{23}
\]

This profile is independent of the prime's residue class modulo
\(q_K\). Its arithmetic restriction concerns \(k\), and its prime
transfer uses only the principal character.

## 5. AHVR evaluation of the actual raw moving cost

Assume the same full literal AHVRPNT input and existing anchored
paper lift used in the specialization note. The moving-endpoint
Abel theorem and (23) give

\[
\frac1K\sum_{Z_K<p\le K/5}\Psi_K(p/K)\log p
=\int_{a_K}^{1/5}\Psi_K(x)\,dx+o(1).
\tag{24}
\]

The error in (22) contributes at most
\(O(q_K\log K/K)=o(1)\) after normalization by \(K^2\):
the same prime estimate gives
\(\sum_{p\le K}\log p/p=O(\log K)\).

It remains to evaluate the principal integral. Put

\[
\mathfrak H_q(T)=
\sum_{\substack{1\le k\le T\\(k,q)>1}}\frac1k,
\qquad \rho_q=\frac{\varphi(q)}q.
\]

All prime factors of \(q_K\) exceed \(11\), so every nonunit
positive integer is at least \(13\). For
\(v\le1+\beta_K<13/5\), the upper cutoff \(x\le1/5\)
therefore removes no such multiplier after changing variables
\(v=kx\). Finite summation and integration give exactly, up to
irrelevant integration endpoints,

\[
\int_{a_K}^{1/5}\Psi_K(x)\,dx
=6\int_0^{1+\beta_K}
\mathcal L_{\beta_K}(v)\,
\mathfrak H_{q_K}(v/a_K)\,dv.
\tag{25}
\]

For \(T\ge q\), inclusion-exclusion and the harmonic-number
estimate give

\[
\mathfrak H_q(T)
=(1-\rho_q)(\log T+\gamma)
-\rho_q\sum_{\ell\mid q}\frac{\log\ell}{\ell-1}
+O\!\left(\frac{\tau(q)}T\right).
\tag{26}
\]

Here the sum is over prime divisors. To see the sign, expand
\(\sum_{(k,q)=1,k\le T}1/k
=\sum_{d\mid q}\mu(d)H_{\lfloor T/d\rfloor}/d\)
and use
\(\sum_{d\mid q}\mu(d)\log d/d
=-\rho_q\sum_{\ell\mid q}\log\ell/(\ell-1)\).

For each fixed \(v>0\), \(T=v/a_K=vq_K(\log K)^2\ge q_K\)
eventually. The retained filter product has
\(\rho_{q_K}\to0\) and
\(\log\log K=o(\log q_K)\).
For the second assertion, the principal prime estimate already
in use gives
\(\log q_K\sim\sqrt{\log K}\).
Also

\[
\sum_{\ell\mid q_K}\frac{\log\ell}{\ell-1}
\le\frac{\log q_K}{12},
\qquad \tau(q_K)\le q_K.
\]

Equation (26) consequently implies

\[
\frac{\mathfrak H_{q_K}(v/a_K)}{\log q_K}\longrightarrow1.
\tag{27}
\]

For all \(v\) in the bounded support,
\(\mathfrak H_q(v/a_K)\le H_{\lfloor(1+\beta_K)/a_K\rfloor}
=O(\log q_K)\).
The bounded trapezoids converge to \(\mathcal L_{3/40}\).
Dominated convergence in (25), followed by (20), proves

\[
\frac1{\log q_K}\int_{a_K}^{1/5}\Psi_K(x)\,dx
\longrightarrow
12\frac3{40}\frac{37}{40}
=\frac{333}{400}.
\tag{28}
\]

Combining (22)--(28) yields the actual numerator valuation
asymptotic

\[
\boxed{
\sum_{Z_K<p\le K/5}R_W(p)\log p
=\left(\frac{333}{400}+o(1)\right)K^2\log q_K.
}
\tag{29}
\]

The extra term \(6m_0\) in (2) contributes
\(O(K\log K)=o(K^2)\). Thus the raw leading-coefficient
cost has the same asymptotic:

\[
\boxed{
R_K^{\mathrm{mov}}:=
\sum_{Z_K<p\le K/5}
v_p(\operatorname{lc}\Delta_K)\log p
=\left(\frac{333}{400}+o(1)\right)K^2\log q_K.
}
\tag{30}
\]

This is a concrete AHVR specialization to the actual retained
selector and numerator, rather than a freely assumed profile.
The full character theorem is available, but this particular
calculation only uses its uniform principal-character consequence.

### Full expansion and the same normalization constant as the energy

The harmonic calculation gives more than the leading equivalent.
Put \(\beta=3/40\), \(\alpha=333/400\), and

\[
\sigma_q=\sum_{\ell\mid q}\frac{\log\ell}{\ell-1},
\qquad
C_\beta=
6\int_0^\beta\int_\beta^1\log(v^2-u^2)\,dv\,du.
\]

The constant \(C_\beta\) has exactly the same definition as in the
retained analytic energy. The energy contains \(-C_\beta\), whereas
the raw moving cost below contains \(+(1-\rho_{q_K})C_\beta\).
These occurrences cancel to an \(o(1)\) residual when the combined
raw cost is added to the energy.
Then

\[
\boxed{
\begin{aligned}
\frac{R_K^{\mathrm{mov}}}{K^2}
={}&\alpha\left[
(1-\rho_{q_K})
\bigl(\log q_K+2\log\log K+\gamma\bigr)
-\rho_{q_K}\sigma_{q_K}\right]\\
&+(1-\rho_{q_K})C_\beta+o(1).
\end{aligned}
}
\tag{30a}
\]

Here \(\gamma\) is Euler's constant.
To justify the additive \(o(1)\), integrate (26) first over
\(v\ge q_Ka_K=1/(\log K)^2\).
Its error contributes at most

\[
O\!\left(
\tau(q_K)a_K\int\frac{\mathcal L_{\beta_K}(v)}v\,dv
\right)
=O(\tau(q_K)a_K)=o(1),
\]

because \(\mathcal L_{\beta_K}(v)\le v\) and its support is bounded.
On the omitted interval, the trapezoid equals \(v\) eventually.
The difference between its true harmonic integrand and the formula
extended to this interval has integral
\(O(\log q_K/(\log K)^4)=o(1)\).
The logarithmic singularity at zero is integrable against \(v\,dv\).

Finally,

\[
\mathcal L_\beta
=\mathbf1_{[\beta,1]}*\mathbf1_{[-\beta,\beta]}
\quad\text{almost everywhere},
\]

so Fubini gives

\[
6\int_0^{1+\beta}\mathcal L_\beta(v)\log v\,dv
=C_\beta.
\]

Replacing \(\beta_K\) by \(\beta\) changes the result by \(o(1)\):
\(\beta_K-\beta=O(1/K)\), the mass
\(2\beta_K(1-\beta_K)\) is smooth, and the logarithmic integral is
smooth near \(\beta=3/40\).
The multiplying logarithms are \(O(\log K)\).
The prime-transfer error, the finite counting error, and the
\(6m_0\) contribution were already \(o(1)\) after normalization.

The term \(-\alpha\rho_{q_K}\log q_K\) must be retained for an
additive \(O(1)\) expansion; \(\rho_{q_K}\to0\) alone permits it to
be discarded only relative to the leading \(\log q_K\) scale.

## 6. The content recovery required by a bounded moving budget

Define

\[
\Gamma_K^{\mathrm{mov}}
=\sum_{Z_K<p\le K/5}\gamma_p(\Delta_K)\log p,
\qquad
\eta_K^{\mathrm{mov}}
=\frac{\Gamma_K^{\mathrm{mov}}}{R_K^{\mathrm{mov}}}.
\]

Equation (30) makes the denominator positive eventually.
Since a minimum coefficient valuation is at most the leading
coefficient valuation, \(\eta_K^{\mathrm{mov}}\le1\).
It need not be nonnegative and is not a probability.

The exact identity is

\[
M_K
=R_K^{\mathrm{mov}}-\Gamma_K^{\mathrm{mov}}
=R_K^{\mathrm{mov}}(1-\eta_K^{\mathrm{mov}}).
\tag{31}
\]

Therefore, along any specified cofinal set, a bounded
\(M_K/K^2\) is equivalent to

\[
1-\eta_K^{\mathrm{mov}}
=O(1/\log q_K).
\tag{32}
\]

On such a bounded-rate set, the sharper normalized identity is

\[
\frac{M_K}{K^2}
=
\frac{333}{400}\,\log q_K\,
\bigl(1-\eta_K^{\mathrm{mov}}\bigr)+o(1).
\tag{33}
\]

The \(o(1)\) follows from (30) multiplied by the bounded
rate in (32); it is not asserted without that qualification.

Equation (30) is new arithmetic information behind this rate:
the moving raw cost grows on the scale \(K^2\log q_K\).
It must not be confused with the smaller
\(K^2\log\log K\) raw filter-prime cost.

The local-basis theorem (13) proves a genuine content saving,
and improves the available moving upper profile, but its bound
does not establish (32) with a usable constant.
Further coefficient cancellation, beyond this proved
entrywise local-disc extraction, remains necessary.
No lower bound for \(c_K(p)\), upper bound for the actual
Gauss content, or impossibility result for the family follows.

## 7. Source and evidence boundary

The actual moments, determinant, and leading coefficient are
from the retained collision-minor note:

https://github.com/randogelist/attack-on-stokes/blob/9df9e6065abe10524ba06c92f03ed11784fce591/Irrationality-snipa/ZETA7_COLLISION_MINORS_AND_ENERGY.txt

The exact rational-pole functional, affine distribution,
integral fixed point, and prior nonfilter estimate are from
Sections 1--7 of:

https://github.com/randogelist/attack-on-stokes/blob/9df9e6065abe10524ba06c92f03ed11784fce591/Irrationality-snipa/ZETA7_NONFILTER_COST_AND_POLE_RENORMALIZATION.txt

The moving-window transfer and its precise full-AHVRPNT
dependency are in:

https://github.com/randogelist/attack-on-stokes/blob/9df9e6065abe10524ba06c92f03ed11784fce591/attack-on-zeta-odd/Zeta7Spine/AHVRPNT_WITNESS_SPECIALIZATION.md

The local-disc basis estimate, its determinant consequence,
the exact multiplier/trapezoid calculation, and the raw moving
asymptotic are derived in this note. Independent mathematical review
checked the full-functional local-disc argument, exact counting,
endpoint-BV transfer, harmonic expansion, and constant normalization,
with no concrete defect found in the formulas. The wording about
the energy constant was clarified to distinguish its opposite
occurrences in the analytic and arithmetic expressions.
These are paper results, not native Lean results.
No numerical experiment, Lean/Lake/kernel execution, hashing,
runtime-state query, or worker submission was performed in preparing
this note.
