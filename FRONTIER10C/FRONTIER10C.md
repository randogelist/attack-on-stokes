# FRONTIER10C PreFix 2 · Cantor tails, algebraic independence and prime certificates

**main · Discussion · 22 December 2026**

Three statements connect the branch. E08 gives joint algebraic independence of values at positive algebraic points below one. E09 recovers a degree-bounded polynomial in the generators from finitely many exact coefficients. E10 turns any one accepting prime into a transcendence certificate **for a series already known to belong to this algebra**.

The arguments below are on paper. The package defines all ten Lean propositions and includes a candidate proof for every numbered statement. No Lean compilation or kernel check was performed for this package.

## Index

| ID | Identity | Direct inputs | What it gives |
|---|---|---|---|
| E01 | Factorial bands | Binary prefixes | One marker per path per band |
| E02 | Leading term of an Euler derivative tail | E01 | An asymptotic with a geometric error bound |
| E03 | Separation beyond every power | E01, E02 | Continuum many ordered infinitesimal scales |
| E04 | Logarithmic decoding | E01, E02 | A real parameter and exact recovery of late prefixes |
| E05 | Dominance of Laurent monomials | E01, E02, E03 | The largest differing path decides the comparison |
| E06 | Valuation of a quotient | E05 | A non-Archimedean ordered field of sequence germs |
| E07 | Exact truncation and arithmetic lower bound | E01, number field norm | A gap between zero and a nonzero truncated value |
| E08 | Joint algebraic independence | E01, E02, E03, E07 | All paths, all Euler orders and all allowed points together |
| E09 | Finite coefficient reconstruction | E01, Vandermonde determinant | Recovery of any polynomial of bounded degree on known paths |
| E10 | Single-prime equivalence | E08, E09 | A finite positive witness and a sufficient prime bound |

E04 and E06 describe the scale structure. Neither is needed as an assumption for E08. E09 works over formal series independently of E08. The numerical conclusion uses E08.

## Objects and scope

Write \(I=\{0,1\}^{\mathbb N_{>0}}\) in lexicographic order. For \(\omega\in I\) let

\[
k_n(\omega)=2^n+\sum_{j=1}^n\omega_j 2^{n-j},
\qquad L_\omega(n)=k_n(\omega)!,
\qquad M_n=(2^n)!,\quad B_n=(2^n-1)! .
\]

Depth zero is a sentinel with \(k_0=1\). Every series starts at depth one. Define the Euler operator \(\Theta=Z\,d/dZ\) and

\[
 F_\omega=\sum_{n\ge1}Z^{L_\omega(n)},\qquad
 X_{\omega,j}=\Theta^jF_\omega
  =\sum_{n\ge1}L_\omega(n)^j Z^{L_\omega(n)},\qquad j\ge0.
\]

The allowed algebra is \(\mathcal A=\mathbb Q[X_{\omega,j}:\omega\in I,\ j\ge0]\subset\mathbb Q[[Z]]\). A presentation \(H=P(X)\) uses a finite list of variables and rational coefficients. Merge identical labels before talking about the degree or active variables of \(P\). The bare variable \(Z\) is excluded as an extra generator. Each finite expression converges absolutely for \(|Z|<1\).

Write \([H]_{<M}=\sum_{m<M}h_mZ^m\) for \(H=\sum h_mZ^m\). At a common real \(0<t<1\), put

\[
R_n(H;t)=H(t)-[H]_{<M_n}(t),\quad
E_\omega(n)=R_n(F_\omega;t),\quad
s_{\omega,j}(n;t)=L_\omega(n)^j t^{L_\omega(n)} .
\]

The subscript \(n\) always synchronizes the cutoff across paths. Only the arithmetic statements require algebraicity of the point. In Lean, `w 0` is the first bit and `marker w 1` is the first series exponent.

## E01 · Factorial bands

\[
\boxed{k_{n+1}=2k_n+\omega_{n+1},\qquad
 M_n\le L_\omega(m)<M_{n+1}\ \Longleftrightarrow\ m=n,\qquad
 M_n=2^n B_n.}
\]

The binary leading digit gives \(2^n\le k_n<2^{n+1}\). Factorial is strictly increasing on positive integers. Different depth bands are disjoint. Once \(k_n(\alpha)<k_n(\beta)\), doubling and adding a bit preserves that strict inequality at each later depth. At all such depths,

\[
L_\beta(n)\ge(k_n(\alpha)+1)L_\alpha(n)\ge (2^n+1)L_\alpha(n).
\]

The same last bound holds for \(L_\omega(n+1)\) relative to \(L_\omega(n)\).

## E02 · Leading tail with Euler weights

For fixed \(t,j\), abbreviate \(L=L_\omega(n)\) and \(L'=L_\omega(n+1)\). Then

\[
\boxed{R_n(X_{\omega,j};t)=L^j t^L+O_{j,t}((L')^j t^{L'})
    \sim L^j t^L.}
\]

The difference \(R_n-R_{n+1}\) equals \(L^jt^L\) exactly. For \(A\ge1\),

\[
\sum_{m\ge A}m^j t^m\le A^j t^A\sum_{r\ge0}(1+r)^j t^r.
\]

This bounds the remaining tail at \(A=L'\). Since \(L'\ge2L\), the exponential decay in \(L'-L\) dominates the polynomial factor. This also proves summability.

## E03 · Separation beyond every power

\[
\boxed{\alpha<_{\rm lex}\beta\quad\Longrightarrow\quad
  \forall q>0,\quad \frac{E_\beta(n)}{E_\alpha(n)^q}\longrightarrow0.}
\]

Indeed the ratio is asymptotic to \(t^{L_\beta(n)-qL_\alpha(n)}\), and E01 sends the exponent to \(+\infty\). The threshold can depend on the pair and on \(q\). Thus the family realizes exactly \(2^{\aleph_0}\) distinct orders without the Continuum Hypothesis.

The common cutoff matters. At a cutoff \(L_\alpha(n)+1\) after separation, the first remaining \(\alpha\)-marker is \(L_\alpha(n+1)>L_\beta(n)\), while the \(\beta\)-marker at depth \(n\) remains. The order reverses along those cutoffs.

## E04 · Decoding a path from tails

Put \(u_\omega=\sum_{j\ge1}\omega_j2^{-j}\). Then

\[
\boxed{\lim_{n\to\infty}
\frac{\log\log(1/E_\omega(n))}{n2^n\log 2}=1+u_\omega,\qquad
\operatorname{nint}\!\left(\frac{\log E_\omega(n)}{\log t}\right)=L_\omega(n)
\ \text{eventually}.}
\]

Here \(\operatorname{nint}\) rounds to the nearest integer. E02 gives \(\log\log(1/E_\omega)=\log L_\omega+\log|\log t|+o(1)\). Use \(\log(k!)=k\log k-k+O(\log k)\) and \(2^{-n}k_n\to1+u_\omega\) for the limit. The rounding error is bounded by

\[
0\le L_\omega(n)-\frac{\log E_\omega(n)}{\log t}
 \le \frac{\log(1+t^{L'-L}/(1-t))}{|\log t|}\longrightarrow0.
\]

Thus sufficiently late exact tails recover the factorial, its positive index and the entire prefix. The limit alone gives \(3/2\) for both \(0111\ldots\) and \(1000\ldots\). Their factorial indices differ by one and E03 still separates them. Rounding presumes adequate accuracy in the logarithm.

## E05 · Dominance of Laurent monomials

For \(a\in\Gamma=\bigoplus_{\omega\in I}\mathbb Z\), write \(E^a=\prod E_\omega^{a_\omega}\). Compare \(a\ne b\) at the lexicographically **largest** path \(\gamma\) where they differ. Give \(\Gamma\) the order in which \(a>b\) means \(a_\gamma>b_\gamma\). Then

\[
\boxed{\frac{E^a}{E^b}\to0\quad\Longleftrightarrow\quad a>b.}
\]

Only finitely many paths occur. Every smaller path has \(L_\omega(n)=o(L_\gamma(n))\). Taking logarithms gives
\[
\log(E^a/E^b)=\log t\,\big((a_\gamma-b_\gamma)L_\gamma(n)+o(L_\gamma(n))\big).
\]
The ratio goes to infinity in the opposite order and is one for equal vectors. Accordingly every nonzero Laurent polynomial \(A=\sum c_a E^a\) is asymptotic to \(c_{a_0}E^{a_0}\) at its least supported exponent \(a_0\). In particular no nonzero polynomial with constant real coefficients vanishes eventually on these sequences.

## E06 · The non-Archimedean field

Identify two sequences if they agree from some point onward. The ambient ring has zero divisors, but E05 makes every nonzero Laurent polynomial eventually nonzero. Its reciprocal exists as a germ. Let \(K=\mathbb R(E_\omega:\omega\in I)\) be the subfield generated this way. For \(f=A/B\ne0\) with leading terms \(c_a E^a\) and \(d_b E^b\),

\[
\boxed{f\sim(c_a/d_b) E^{a-b},\qquad v(f)=a-b.}
\]

Taking ratios in E05 proves uniqueness and independence of the presentation. Set \(v(0)=+\infty\). Multiplication adds leading exponents. A sum keeps the smaller exponent unless equal leading terms cancel. Thus

\[
v(fg)=v(f)+v(g),\qquad v(f+g)\ge\min(v(f),v(g)).
\]

Every \(a\in\Gamma\) occurs on \(E^a\). On \(v(f)\ge0\), the ordinary real limit is the residue map, with kernel \(v(f)>0\) and image \(\mathbb R\). Every nonzero germ has an eventual sign. In this order \(0<E_\omega<1/N\) for every fixed positive integer \(N\). This is the non-Archimedean property used here. Each individual real \(F_\omega(t)\) retains the ordinary Archimedean order. The map \(H\mapsto R_n(H;t)\) is generally not multiplicative.

## E07 · Truncation commutes with polynomial substitution below a degree bound

For \(n\ge1\) let \(X_i^{<n}\) use just depths \(1,\ldots,n-1\). If \(P\) has total degree \(D<2^n\), then

\[
\boxed{[P(X)]_{<M_n}=P(X^{<n}),\qquad \deg P(X^{<n})\le D B_n<M_n.}
\]

Every retained marker has exponent at most \(B_n\). Every omitted factor contributes at least \(M_n\). At \(D=2^n\) and \(n\ge2\), the component \(Z^{B_n}\) on the all-ones path can occur \(D\) times and reaches \(M_n\) exactly. This shows why the uniform bound is strict.

**Arithmetic separation.** Fix any finite set of coordinates and real algebraic points \(t_i\in(0,1)\), allowing different points. For a fixed rational polynomial \(P\), set \(y_n=P((X_i^{<n}(t_i))_i)\). There is \(C>0\), independent of \(n\), such that

\[
\boxed{y_n=0\quad\text{or}\quad |y_n|\ge e^{-CB_n}.}
\]

Choose a common number field \(K_0\) containing the points and positive integers \(c,s\) with \(cP\) integral and all \(s t_i\) algebraic integers. The element \(z_n=c\,s^{D B_n}y_n\) is integral. Under every embedding, each truncated sum has at most \(B_n\) terms, each bounded by \(B_n^J\max(1,|\sigma(t_i)|)^{B_n}\) for the largest order \(J\). Hence every conjugate of \(z_n\) is at most \(\exp(C_1 B_n)\) in modulus, with \(C_1\) independent of \(n\). If \(z_n\ne0\), its norm is a nonzero integer. Bounding all factors except the original embedding from above, and dividing by \(c s^{D B_n}\), gives the claim. At one rational point \(a/b\) in lowest terms one obtains \( |y_n|\ge 1/(c b^{D B_n})\) when nonzero.

## E08 · Joint algebraic independence of all values

Let \(T=\overline{\mathbb Q}\cap(0,1)\) consist of real algebraic numbers. Then

\[
\boxed{\big(X_{\omega,j}(t)\big)_{(\omega,j,t)\in I\times\mathbb N_0\times T}
\text{ is algebraically independent over }\mathbb Q.}
\]

The statement is simultaneous. A polynomial may mix several paths, derivative orders and points. Identical triples count as one variable.

**Proof.** Suppose a nonzero rational polynomial in distinct triples vanishes at their values \(x=(x_i)\). Choose such a relation \(P\) of least total degree. It has positive degree. Discard inactive variables, and put \(x_i^{(n)}=X_i^{<n}(t_i)\) and \(\delta_i=x_i-x_i^{(n)}\). Let \(J=\max j_i\) and \(\rho=\max t_i<1\). By E02 and a bound on the gradient of \(P\) near \(x\),

\[
|P(x^{(n)})|=O(M_n^J\rho^{M_n}).
\]

Since \(M_n/B_n=2^n\), this is smaller than the nonzero lower bound in E07 for all large \(n\). Thus \(P(x^{(n)})=0\) eventually.

Choose the active variable \(i_*\) with the earliest path, breaking ties by the **largest point** and then the **largest Euler order**. Its tail dominates the other tails. Indeed, across paths \(L_\beta/L_\alpha\to\infty\), so any fixed positive exponential rate on the later path wins over the rate on the earlier path, even allowing powers of both exponents. On a common path the ratio of two distinct bases raised to \(L\) dominates any fixed power of \(L\). At equal base the highest power wins. Consequently \(\delta_i/\delta_{i_*}\to0\) for \(i\ne i_*\). Now

\[
0=\frac{P(x)-P(x^{(n)})}{\delta_{i_*}}
=\sum_i\frac{\delta_i}{\delta_{i_*}}
 \int_0^1(\partial_i P)(x^{(n)}+u\delta)\,du
\longrightarrow(\partial_{i_*}P)(x).
\]

In characteristic zero the active derivative is a nonzero polynomial of lower degree. This contradicts minimality and proves the assertion.

**Two consequences.** For a common \(t\in T\), E07 and the same difference formula give, for nonconstant \(P\) and leading variable \(i_*=(\omega,j)\),

\[
\boxed{\lim_{n\to\infty}\frac{R_n(P(X);t)}{L_\omega(n)^j t^{L_\omega(n)}}=
(\partial_{i_*}P)(X(t))\ne0.}
\]

On the subalgebra using only this and smaller tail scales the normalized limit is a derivation by the polynomial product rule. Applying \(\Theta\) to \(P(X)\) raises the leading Euler order by one on the same path, with the same leading coefficient. Hence \(R_n(\Theta H;t)/R_n(H;t)\sim L_\omega(n)\).

For each fixed \(t\in T\), the image \(\{F_\omega(t):\omega\in I\}\) is a perfect nowhere dense set of cardinality \(2^{\aleph_0}\). The map is continuous by the uniform tail bound after a common prefix. It is injective by independence, so compactness gives a homeomorphism onto its image. Cantor space is perfect and totally disconnected. Its compact image in \(\mathbb R\) is closed and contains no interval. This conclusion concerns this sparse factorial construction. The usual middle-thirds Cantor set contains rational points.

## E09 · Exact recovery from a finite set of coefficients

Fix \(s\ge1\) known distinct paths, all orders \(0,\ldots,J\) and a degree bound \(D\). Missing orders can be included as unused variables. Choose depth \(n\ge1\) where the \(s\) prefixes are distinct and **each** \(k_n(\omega)>D\). Such \(n\) exists. The coarser sufficient condition \(2^n>D\) still requires separated prefixes.

Take \(J+1\) markers on each path at depths \(n,\ldots,n+J\). Index the \(r=s(J+1)\) chosen markers by \(h=(\omega,b)\), with \(L_h=L_\omega(n+b)\). Define

\[
Y_{\omega,a}=\sum_{b=0}^J L_{(\omega,b)}^{a}W_{\omega,b},
\qquad Q(W)=P(Y),\qquad H=P(X).
\]

For every \(\nu\in\mathbb N_0^r\) with \(|\nu|\le D\),

\[
\boxed{[Z^{\sum_h\nu_h L_h}]H=[W^\nu]Q.}
\]

**Why the indices isolate the right terms.** Each term on the left comes from at most \(D\) factorials. Compare its multiplicities to the prescribed ones. If they differ at any factorial index at least the smallest selected index, take the largest such \(k\) and cancel the common terms. The side with a remaining \(k!\) is at least \(k!\) there. The lower terms on the opposite side total at most \(D(k-1)!<k!\). Equality is impossible. All high multiplicities therefore match. The prescribed sum has no lower terms, so positivity excludes any extra terms. A chosen marker belongs to exactly one path in the list by E01 and prefix separation. Its weight in order \(a\) is \(L_h^a\). Expanding the polynomial now gives the identity, including multiplicities and cancellations.

The matrix \(V\) of \(Y=VW\) consists of square Vandermonde blocks with determinants \(\prod_{b<c}(L_{(\omega,c)}-L_{(\omega,b)})\ne0\). Since \(\deg Q\le D\),

\[
\boxed{P(U)=Q(V^{-1}U),\qquad
\#\{\text{samples}\}=\binom{D+r}{r},\qquad
\max\{\text{sample index}\}\le D L_{\max}.}
\]

This determines the entire polynomial, including the constant. The number of samples equals the dimension of the degree-bounded polynomial space. Fewer fixed rational linear coefficient measurements cannot distinguish every such polynomial, by rank-nullity. The degrees sampled may be enormous.

**A single block also reveals derivatives.** At any selected marker \(L=k!\) on path \(\omega\), for \(0\le u<L\),

\[
\boxed{[Z^{L+u}]H=\sum_{a=0}^J L^a [Z^u](\partial_{\omega,a}P)(X).}
\]

A product of only smaller markers has degree at most \(D(k-1)!<L\). A larger marker contributes at least \((k+1)!\ge2L\), and two copies of \(L\) also reach \(2L\). Exactly one copy of \(L\) contributes. The possible choices of that factor give the displayed partial derivatives. For fixed \(u\) below all \(J+1\) markers on the path, Vandermonde inversion recovers every derivative coefficient, including those on paths hidden by a larger analytic tail.

**Cancellation example.** On a path beginning with \(10\), let \(F=F_\omega\) and \(H=F\,\Theta F-6F^2\). Use \(n=1,J=1,D=2\). Here \(k_1=3>D\), \(L_1=6\) and \(L_2=720\). Thus

\[
Q=(W_1+W_2)(6W_1+720W_2)-6(W_1+W_2)^2
=714W_1W_2+714W_2^2.
\]

| Degree in \(H\) | 0 | 6 | 12 | 720 | 726 | 1440 |
|---|---:|---:|---:|---:|---:|---:|
| Coefficient | 0 | 0 | 0 | 0 | 714 | 714 |

The degree-12 coefficient cancels exactly. The mixed sample at 726 recovers the first signal. The determinant is 714.

## E10 · One prime for a fixed series

For reduced fractions \(h_m=\operatorname{num}(h_m)/\operatorname{den}(h_m)\) with positive denominator, define

\[
G_H(p)\iff p\text{ is prime}\ \land\
\exists\,1\le m<p,\quad
p\nmid\operatorname{num}(h_m)\ \land\ p\nmid\operatorname{den}(h_m).
\]

Fix \(H=P(X)\in\mathcal A\) before choosing the prime. For every \(t\in T\),

\[
\boxed{(\exists p\in\mathbb N,\ G_H(p))
\ \Longleftrightarrow\ H\notin\mathbb Q
\ \Longleftrightarrow\ \operatorname{Transcendental}_{\mathbb Q}(H(t)).}
\]

Here \(H\notin\mathbb Q\) means a nonconstant formal series. In fact **one accepting prime works simultaneously at all the allowed points**, since \(G_H\) is independent of \(t\).

**Proof.** Acceptance exhibits a nonzero positive-degree coefficient. Conversely any such coefficient gives acceptance at every prime larger than its degree, absolute numerator and denominator. For the second equivalence, a nonconstant series requires a nonconstant polynomial presentation. If \(H(t)\) were algebraic, a nonzero univariate rational polynomial \(A\) would vanish there. The composition \(A(P)\) is a nonzero polynomial by its highest degree term, contradicting E08. A constant formal series has rational value. E09 independently proves that a nonconstant polynomial in distinct labels cannot expand to a constant series.

**A sufficient prime from the presentation.** Suppose \(D\ge1\) bounds the degree of the nonconstant polynomial. With the choices in E09, take \(c\ge1\) with \(cP\) integral and let \(\operatorname{ht}(cP)\) be the largest absolute integer coefficient. Then

\[
\boxed{p\text{ prime},\quad
p>\max\{D L_{\max},\operatorname{ht}(cP),c\}
\quad\Longrightarrow\quad G_H(p).}
\]

Indeed \(cP\) stays nonconstant modulo \(p\). Within each block the selected markers are distinct positive integers smaller than \(p\), so the Vandermonde change of variables is invertible modulo \(p\). Some positive-degree coefficient of \(cQ\) is therefore nonzero modulo \(p\). By E09 it equals an integer \(c h_m\) with \(1\le m\le D L_{\max}<p\). Since \(p\nmid c\), the reduced \(h_m\) passes the test. This provides a finite bound on the search via the next prime. For a known nonzero coefficient, the direct bound in the preceding proof can be much smaller.

| Input | Exact finite witness | Meaning |
|---|---|---|
| Any unscaled \(F_\omega\) | \(p=7\), \(m=2\) or \(6\), \(h_m=1\) | One common prime for every path |
| \(F\Theta F-6F^2\) on prefix \(10\) | \(p=727\), \(m=726\), \(h_m=714\) | The first nonzero term survives the cancellation |
| Same expression | Every prime \(p>1440\), starting with 1447 | The E09 bound guarantees success |
| \((F\Theta F-6F^2)/5+1/11\) | \(p=1451\), \(m=726\), \(h_m=714/5\) | The constant denominator need not enter the test |
| \(Z^2\), outside \(\mathcal A\) | \(p=7\), \(m=2\), \(h_m=1\) | At \(t=1/2\) the value is \(1/4\). Membership is essential |

**Exact prime threshold for a single generator.** For \(X_{\omega,j}=\Theta^jF_\omega\) put \(L=L_\omega(1)\). Coefficients below \(L\) vanish. The coefficient at \(L\) equals \(L^j\), including \(1\) when \(j=0\). A prime \(p>L\) cannot divide \(L^j\), so
\[
 G_{X_{\omega,j}}(p)\iff p\text{ is prime and }p>L.
\]
Since \(L\) is 2 or 6 and both occur,
\[
 \boxed{(\forall\omega\ \forall j\ge0,\ G_{X_{\omega,j}}(p))
 \iff p\text{ is prime and }p\ge7.}
\]
The least uniform witness is 7. Only the first bit and \(p\) are required to decide this predicate on a specified generator. For the polynomial \(7F_\omega\), every coefficient is divisible by 7. The uniform witness does not extend to all nonconstant expressions.

**Computability and the frozen harness.** A bounded coefficient test is executable given a coefficient procedure or sufficient path bits. For a fixed \(p\) only depths whose markers are below \(p\) can contribute. Computing the first \(p\) coefficients uses finitely many bits even for paths specified by an oracle. A general infinite path need not be computable. No finite prefix establishes that an unrelated series belongs to \(\mathcal A\).

At a rational \(0<t<1\), choose rational \(t<r<1\). Bound the weighted norm \(\sum_m |h_m|r^m\) by a rational \(U\) computed from the expression. For generators use
\[
\sum_{m\ge1} m^j r^m\le j!\sum_{m\ge0}\binom{m+j}{j}r^m
=\frac{j!}{(1-r)^{j+1}}.
\]
Use absolute values for constants, addition of bounds for sums and multiplication for products. The error after degrees \(<N\) is at most \(U(t/r)^N\). For any integer \(T_0>0\), a search for the first \(N\) with \(U(t/r)^N\le 1/T_0\) terminates and supplies the accuracy cutoff for all later truncations.

At this rational point, let \(C_{H,t}\) be the existing PrimeHarness level checker with such a cutoff. Its `Input.fixed_iff` applied to E10 gives

\[
\boxed{\forall p,\quad G_H(p)\ \Longrightarrow\
 p\text{ prime}\ \land\ \forall d\in\mathbb N\ \exists k\ge1,\
 C_{H,t}(d,p^k)=\mathrm{true}.}
\]

The same \(p\) is retained. The exponent may depend on \(d\). The optional adapter uses the numerical theorem to provide soundness to the existing interface. This is a compatibility result. Using that adapter to prove E08 would be circular. An accepting prime for an arbitrary series, or an approximation to a prescribed constant such as \(\zeta(3)\), supplies no such result.

## Evidence and formal scope

The [source map](README.md) lists the ten candidate proofs. `FRONTIER10C.main` combines them into `Targets`. The PreLean statement module is unchanged. The earlier E-01 receipt concerns the generic conditional theorem only. No native compilation or verification is claimed for this package.

**E07 in the default draft.** In a number field containing the points, take the logarithmic height \(h\) and put \(c=\operatorname{totalWeight}(K)\log 2\). The addition and multiplication inequalities give \(h(m)\le mc\) by induction and
\(h(m^j t^m)\le m(jc+h(t))\). Each new marker is at most \(B_{n+1}\) and \(2B_n\le B_{n+1}\) for \(n\ge1\). Hence induction bounds the height of the prefix by \(2(c+jc+h(t))B_n\). The height inequalities propagate a bound of the form \(C B_n\) through a fixed polynomial. Applying the real embedding to the inverse gives \(\exp(-h(y_n))\le |y_n|\) when \(y_n\ne0\). The separate optional norm draft follows the earlier proof above.

**E08–E10 in the draft.** The proof of the normalized difference uses polynomial induction with all unused coordinates frozen. For soundness, joint independence makes the evaluation homomorphism injective. Algebraicity would then pull back to the polynomial and push forward to its formal expansion. A rational formal series algebraic over the constant field is constant. Indeed its difference from its constant term would otherwise divide a nonzero rational constant, which contradicts taking constant terms. E09 gives the converse by placing all finitely many variables of the presentation in a single rectangle and comparing samples with the constant polynomial.

The finite verifier needs equality of the supplied coefficients only at \(1\le m<p\). The adapter also needs a proof of evaluation accuracy at the chosen rational point. Sample-count optimality, the auxiliary derivative block identity, the sufficient large-prime bound and the topological corollaries remain on paper.

The included Node checks use exact finite arithmetic. `Recover.cjs` reconstructed 37 polynomials from 892 sampled coefficients and compared 146 entire sparse derivative blocks. `Gate.cjs` tested the example, controls and 36 additional rational polynomial cases. `Prefix.cjs` tests restricted coefficient reads and both boundaries, including all 256 length-eight prefixes at prime 7. `Check.cjs` covers small prefix bands, dominance comparisons, low-degree truncations and failure cases. The reports specify exactly which finite statements were tested. They cannot establish infinite limits, algebraic independence or Lean elaboration.

## Provenance

The definitions continue `PrimeBaseCantor.md`, `CantorSeries.md` and `CantorTailOrders.md`. The package adds the explicit sampling formula and its inverse, the block formula and the presentation-based prime bound. No claim of priority in the literature is made.

The optional adapter uses the original [frozen endpoint](https://github.com/randogelist/attack-on-stokes/blob/81684084913f149ddf74f78181fe5ef793350720/PrimeHarness/PrimeHarness/TRANSCENDENCE_THEOREM.lean) and [series verifier interface](https://github.com/randogelist/attack-on-stokes/blob/81684084913f149ddf74f78181fe5ef793350720/PrimeHarness/PrimeHarness/SeriesEndpoint.lean). The input series, rational evaluation point and verifier are fixed before the prime is selected.
