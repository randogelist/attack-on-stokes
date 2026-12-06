# Bernoulli jet rank and the actual zeta(7) Loewner pencil

**Branch:** main  
**Target:** B-Tier paper development  
**Date:** 2026-12-06  
**Scope:** the retained actual zeta(7) determinant, its polynomial quotient matrix, and its actual harmonic diagonal.

This note proves finite algebraic identities and bounds on paper. It supplies neither a cofinal small-prime budget nor an irrationality proof. It records no Lean execution, native work pass, final certification, database admission, or runtime observation. No numerical experiment, hashing, or CI/status polling was used to prepare it.

## 1. Objects and conventions

Let A and J be finite disjoint sets of positive integers, with every element of A smaller than every element of J. Let r be a positive integer and set

\[
 W(t)=\prod_{a\in A}(t+a^2)^r,\qquad
 D(t)=\prod_{j\in J}(t+j^2),\qquad
 d=\deg W,\quad h=|J|\ge1,\quad z_j=-j^2.
\]

The structural identities and rank statements below also apply to any monic integral W with W(z_j) nonzero. The explicit valuation-one and valuation-two specialization in Section 4 uses the displayed product with bounded integer indices. The retained moment functional is

\[
 M_n=\mu_{\rm poly}(t^n)
 =(-1)^nB_{2n+2}\frac{(2n+3)(2n+4)(2n+5)(2n+6)(2n+7)}{720},
\tag{1.1}
\]

and its simple-pole extension is

\[
 \mu_X\!\left(\frac1{t+j^2}\right)
 =j^6\left(X-H_j^{(7)}\right)+\frac1{2j}-\frac16,
 \qquad H_j^{(7)}=\sum_{a=1}^j a^{-7}.
\tag{1.2}
\]

Polynomial division and partial fractions define it on the rational functions used here. Define

\[
 \begin{split}
 G(X)_{i\ell}&=\mu_X\!\left(\frac{W(t)t^{i+\ell}}{D(t)}\right),\quad 0\le i,\ell<h,\\
 P_{i\ell}&=\mu_{\rm poly}\!\left(\operatorname{quo}(Wt^{i+\ell},D)\right),\\
 F(X)&=\frac{\det G(X)}{\operatorname{lc}(\det G)}.
 \end{split}
\tag{1.3}
\]

The leading coefficient is nonzero. The polynomial F is monic. For a prime p, write v=v_p and

\[
 \gamma_p(F)=\min_i v([X^i]F),\qquad c_p(F)=-\gamma_p(F)\ge0.
\tag{1.4}
\]

We use the valuation of zero as positive infinity. A bar denotes reduction of a p-integral object modulo p. For a rational function regular at infinity up to a polynomial part, [R]_+ denotes its polynomial part and [R]_- its strictly negative-power Laurent part. All series below are formal; no analytic convergence is assumed.

The basic identities and rank statements require only p>7. The simplification to valuation-one and valuation-two pole clusters additionally requires p^2>2K when all indices are at most K. That extra condition is not used for the later filter-prime statements.

## 2. The exact reduced Bernoulli Cauchy series

Fix p>7 and put

\[
 m=(p-1)/2,\qquad \epsilon=(-1)^m,\qquad A_p(Z)=Z^m-\epsilon.
\]

The roots of A_p in the residue field are exactly the nonzero negative squares, each with multiplicity one.

**Theorem 2.1.** Every pM_n is p-integral, and in the formal Laurent series field over the residue field,

\[
 \boxed{\displaystyle
 \sum_{n\ge0}\overline{pM_n}\,Z^{-n-1}
 =-\frac1{6A_p(Z)^6}.}
\tag{2.1}
\]

**Proof.** The denominator statement in von Staudt--Clausen gives

\[
 pB_{2n+2}\equiv
 \begin{cases}-1 & p-1\mid 2n+2,\\0 & p-1\nmid 2n+2\end{cases}\pmod p.
\]

Since 720 is a p-unit, this also proves p-integrality in (1.1). In the nonzero case write n+1=m\ell. Then

\[
 \overline{pM_{m\ell-1}}
 =-\frac{\epsilon^\ell}{6}\binom{\ell-1}{5}.
\tag{2.2}
\]

Indeed, the five factors reduce to \((1-\ell),\ldots,(5-\ell)\), whose product is -120 times the displayed binomial coefficient; the two signs from \((-1)^n\) and \(pB_{2n+2}\) give \(\epsilon^\ell\). Finally

\[
 \sum_{\ell\ge1}\binom{\ell-1}{5}u^\ell=\frac{u^6}{(1-u)^6}.
\]

Substitute \(u=\epsilon Z^{-m}\) and use \(\epsilon^6=1\). This proves (2.1). **End of proof.**

An equivalent finite-jet formula, useful for checking the order six, is

\[
 \overline{p\mu_{\rm poly}(Q)}
 =\frac1{720}\sum_{a\in\mathbf F_p}
 \left.\frac{d^5}{dz^5}\bigl(z^7\overline Q(-z^2)\bigr)\right|_{z=a}.
\tag{2.3}
\]

To prove it, apply \(pB_n=\sum_{a\in\mathbf F_p}a^n\) in the residue field to the differentiated polynomial. The term a=0 vanishes. Pairing a and -a shows that the coefficient of the fifth derivative of Q at \(-a^2\) is a nonzero multiple of \(a^{12}\). Thus each nonzero negative-square class carries a full six-jet functional. The exact annihilator ideal of the resulting polynomial functional is \((A_p^6)\), also directly visible in (2.1).

## 3. Polynomial quotients: proper rational part and exact Hankel rank

For \(n\ge0\) let

\[
 q_n=\mu_{\rm poly}(\operatorname{quo}(Wt^n,D)).
\]

Monic division has integral coefficients, so pq_n is p-integral. Theorem 2.1 implies

\[
 \boxed{\displaystyle
 \sum_{n\ge0}\overline{pq_n}\,Z^{-n-1}
 =\left[-\frac{\overline W(Z)}{6\overline D(Z)A_p(Z)^6}\right]_- .}
\tag{3.1}
\]

Here is a direct proof of the quotient step. For any polynomial Q,

\[
 \overline{p\mu_{\rm poly}(Q)}
 =[Z^{-1}]\left(Q(Z)\frac{-1}{6A_p(Z)^6}\right).
\]

Write WZ^n=DQ+R with deg R<h. The proper rational function R/D times -1/(6A_p^6) has no Z^{-1} term. Therefore replacing Q by WZ^n/D does not alter this coefficient. Reduction commutes with monic division, proving (3.1).

Define the finite integer

\[
 \boxed{\displaystyle
 r_p=\deg\left(
 \frac{\overline D A_p^6}{\gcd(\overline W,\overline D A_p^6)}
 \right).}
\tag{3.2}
\]

The gcd is chosen monic. After cancellation and removal of the polynomial part, the fraction in (3.1) has a coprime numerator and monic denominator of degree r_p. If r_p=0, its proper part is zero.

**Theorem 3.1.** The h by h matrix pP reduced modulo p has rank at most \(\min(h,r_p)\). If \(h\ge r_p\), its rank is exactly \(r_p\). When \(r_p>0\) and \(h\ge r_p\), its leading \(r_p\) by \(r_p\) Hankel minor is nonsingular.

**Proof of the finite leading-minor assertion.** Let a/b be any reduced proper fraction over a field, with b monic of degree r>0 and a coprime to b, and write

\[
 a(Z)/b(Z)=\sum_{n\ge0}q_nZ^{-n-1}.
\]

For f,g of degree less than r, its leading r by r Hankel pairing is

\[
 [Z^{-1}]\frac{a(Z)f(Z)g(Z)}{b(Z)}
 =[Z^{r-1}](afg\bmod b).
\tag{3.3}
\]

The pairing \((f,g)\mapsto[Z^{r-1}](fg\bmod b)\) is perfect: its monomial matrix is anti-triangular with ones on the anti-diagonal. Multiplication by a is invertible modulo b. Hence (3.3) is perfect, and the leading r by r Hankel minor is nonzero. The recurrence supplied by b bounds the rank of every larger Hankel matrix by r. This proves the theorem, including the zero-fraction case separately. **End of proof.**

For h<r_p, no equality claim is made: the leading small Hankel matrix can be singular even when the infinite Hankel rank is r_p.

### Explicit root/pole count

For every nonzero negative-square residue C, including classes containing no pole, put

\[
 m_C=\operatorname{ord}_{t-C}\overline D,\qquad
 n_C=\operatorname{ord}_{t-C}\overline W.
\]

Use m_0,n_0 for the zero class. All roots of the denominator D A_p^6 reduce to these classes; other roots of W do not affect its gcd with that denominator. Consequently

\[
 \boxed{\displaystyle
 r_p=(m_0-n_0)_++\sum_{C\ne0}(m_C+6-n_C)_+.}
\tag{3.4}
\]

A numerator multiplicity \(n_C\ge m_C+6\) cancels the entire local pole-plus-six-jet denominator in this first reduced layer. The zero class has no extra six-jet factor because \(A_p(0)\) is a unit.

## 4. Integral plus low rank, and the improved mixed-minor bound

Choose integral lifts of the reduced proper numerator and monic denominator in (3.1), and let H_0 be their h by h Hankel matrix over the p-adic integers. Then

\[
 pP\equiv H_0\pmod p,
 \qquad P=P_{\rm int}+p^{-1}H_0.
\tag{4.1}
\]

When \(r_p\le h\), the leading \(r_p\) by \(r_p\) minor of \(H_0\) is a unit, so \(H_0\) admits an integral factorization UV of width \(r_p\). When \(r_p>h\), use width h. When \(r_p=0\), use \(H_0=0\). Thus

\[
 \boxed{P=P_{\rm int}+p^{-1}UV,\qquad
 P_{\rm int},U,V\text{ integral},\quad
 \text{width}(U,V)\le\min(h,r_p).}
\tag{4.2}
\]

Every k by k minor therefore obeys

\[
 \boxed{v_p(\det P_{I,J})\ge-\min(k,r_p).}
\tag{4.3}
\]

One proof is to expand in the low-rank perturbation: at most \(r_p\) of its directions can occur in a nonzero minor. Equivalently, \(\operatorname{rank}(pP\bmod p)\le r_p\) gives at least \(k-r_p\) factors of p in any k by k minor of pP when \(k>r_p\).

For the actual diagonal write

\[
 b_j=H_j^{(7)}-\frac1{2j^7}+\frac1{6j^6},\qquad
 u_j=v_p(W(z_j))+6v_p(j),\qquad
 \eta_j=\max(0,-v_p(b_j)).
\tag{4.4}
\]

Partial fractions give exactly

\[
 G(X)=P+V\operatorname{diag}\left(
 \frac{j^6W(z_j)}{D'(z_j)}(X-b_j)\right)V^T,
 \qquad V_{ij}=z_j^i.
\tag{4.5}
\]

**Theorem 4.1.** For every p>7,

\[
 \boxed{\displaystyle
 c_p(F)\le\max_{T\subseteq J}
 \left[
 \min(|T|,r_p)+\sum_{j\in T}u_j
 +\sum_{\substack{j\in T\\k\notin T}}v_p(z_j-z_k)
 +\sum_{j\notin T}\eta_j
 \right].}
\tag{4.6}
\]

**Proof.** Expand the determinant in (4.5) by the subset S of pole terms. Its complementary P minor has order h-|S|, and (4.3) bounds its valuation. Each of the two generalized Vandermonde minors is divisible over the integers by the Vandermonde in the selected nodes. Their combined valuation is at least twice the sum of the selected internal node-difference valuations. The product of the selected pole polynomials contributes

\[
 \sum_{j\in S}\bigl(u_j-v_p(D'(z_j))-\eta_j\bigr).
\]

The leading coefficient of det G has valuation \(\sum_j u_j\). The identity

\[
 \sum_{j\in S}v_p(D'(z_j))
 =2\sum_{\{j,k\}\subset S}v_p(z_j-z_k)
 +\sum_{j\in S,k\notin S}v_p(z_j-z_k)
\]

cancels the internal Vandermonde contribution. Set T=J\S and take the minimum valuation over the finite expansion. Cancellation between terms can only improve this lower valuation bound. This proves (4.6). **End of proof.**

For indices at most K, put \(L=\lfloor\log_p K\rfloor\). Always

\[
 0\le\eta_j\le7L.
\tag{4.7}
\]

If \(p^2>2K\), then \(L\le1\), so \(\eta_j\le7\), and \(\eta_j=0\) for j<p. At filter primes one must retain (4.7); replacing it by 7 is generally invalid.

### Uniform cluster form when p^2>2K

In a nonzero class C, \(v_p(z_j-z_k)=1\) for distinct members and \(v_p(W(z_j))=n_C\). In the zero class, the corresponding valuations are 2 and \(2n_0\), and \(v_p(j)=1\). These assertions follow because nonzero j-k and j+k have absolute value below \(p^2\). Let \(t_C\) count poles in C with j>p, and \(s_C=|T\cap C|\). Formula (4.6) yields

\[
\begin{split}
 c_p(F)\le\max_{0\le s_C\le m_C}\Bigl[&
 \min\bigl(\sum_Cs_C,r_p\bigr)\\
 &+\sum_{C\ne0}\left(s_Cn_C+s_C(m_C-s_C)
                    +7\min(m_C-s_C,t_C)\right)\\
 &+s_0(2n_0+6)+2s_0(m_0-s_0)+7(m_0-s_0)\Bigr].
\end{split}
\tag{4.8}
\]

The polynomial multiplicity n_0 is r times the number of numerator indices divisible by p; its evaluation valuation at a zero-class pole is 2n_0. These quantities must not be conflated.

## 5. One exact Loewner polynomial for the full pole-basis pencil

Put T(t)=W(t)D(t) and define the rational-coefficient polynomial

\[
 u(Z)=\mu_{\rm poly}\!\left(\frac{T(t)-T(Z)}{t-Z}\right),
 \qquad U(Z)=p\,u(Z).
\tag{5.1}
\]

The quotient is a polynomial in both variables. The polynomial U is p-integral by Theorem 2.1. Its complete reduction is

\[
 \boxed{\displaystyle
 \overline U(Z)=\left[-\frac{\overline W(Z)\overline D(Z)}{6A_p(Z)^6}\right]_+.}
\tag{5.2}
\]

Indeed, for any moment sequence, u is the polynomial part of T times its Cauchy series. Equation (5.2) follows from (2.1). It includes the constant term; the Loewner kernel below is insensitive to that constant.

For a polynomial f define its polynomial Loewner kernel

\[
 K_f(Z,Y)=\frac{f(Z)-f(Y)}{Z-Y},\qquad K_f(Z,Z)=f'(Z).
\]

Let l_j=D/(t-z_j), and define the actual pole-basis matrix and leading diagonal by

\[
 B(X)_{jk}=\mu_X(Wl_jl_k/D),\qquad
 d_j=j^6W(z_j)D'(z_j).
\]

Then

\[
 \boxed{B(X)=L_u+\operatorname{diag}(d_j(X-b_j)),
 \qquad (L_u)_{jk}=K_u(z_j,z_k).}
\tag{5.3}
\]

For \(j\ne k\), subtracting \(u(z_j)\) and \(u(z_k)\) produces the polynomial \(WD/((t-z_j)(t-z_k))\). For j=k, differentiation produces

\[
 \frac{W(t)l_j(t)-W(z_j)D'(z_j)}{t-z_j},
\]

which is exactly the required diagonal polynomial quotient. Thus the subtracted constant and the harmonic term have both been retained.

Since the change of basis is invertible and both normalizations are monic,

\[
 \boxed{\displaystyle
 F(X)=\frac{\det B(X)}{\prod_jd_j}
 =\sum_{S\subseteq J}
 \frac{\det L_u[S,S]}{\prod_{j\in S}d_j}
 \prod_{j\notin S}(X-b_j).}
\tag{5.4}
\]

## 6. Integral Newton differences and an actual Hermite rank certificate

The next statement sharpens the polynomial cost in (4.6) without assuming a higher-precision identity.

Fix \(S\subseteq J\). Partition S by its node residues C, including zero, and let \(s_C=|S\cap C|\). Within each class, order the nodes and apply successive prefix divided differences to rows and columns of \(L_u[S,S]\). Denote the resulting matrix by \(H_S\). Polynomial divided differences at integral nodes are integral combinations of polynomial coefficients; no inverse node difference is left in the coefficient formulas. Consequently \(pH_S\) is integral.

The determinant normalization is exact:

\[
 \det H_S=
 \frac{\det L_u[S,S]}
 {\prod_C\prod_{j<k\in S\cap C}(z_k-z_j)^2}.
\tag{6.1}
\]

Modulo p, repeated nodes in a divided difference become Hasse derivatives, including in positive characteristic and without dividing by factorials. Define the finite jet matrix \(J_S\) over the residue field, with indices \((C,a)\), \(0\le a<s_C\), by

\[
 (J_S)_{(C,a),(E,b)}
 =[x^ay^b]K_{\overline U}(C+x,E+y).
\tag{6.2}
\]

The kernel is a polynomial, so this definition is also valid when C=E. We have

\[
 \overline{pH_S}=J_S.
\]

Write \(\rho_p(S)=\operatorname{rank}J_S\), with rank zero for S empty. A rank deficiency of \(|S|-\rho_p(S)\) forces that many factors of p in \(\det(pH_S)\). Hence

\[
 \boxed{\displaystyle
 v_p(\det L_u[S,S])
 \ge2\sum_{\{j,k\}\subset S}v_p(z_j-z_k)-\rho_p(S).}
\tag{6.3}
\]

Pairs in different residue classes have valuation zero, so the sum in (6.3) agrees with the within-class sum used in (6.1).

There is a useful check against Section 3: \(\rho_p(S)\le\min(|S|,r_p)\). To prove this, let c(Z) be the coefficient vector of

\[
 l_Z(t)=\frac{D(t)-D(Z)}{t-Z},
\]

an integral polynomial vector of length h. At the actual nodes,

\[
 L_u[S,S]=C_S^TPC_S,
 \qquad C_S=(c(z_j))_{j\in S}.
\]

Applying the same column divided differences produces an integral matrix C'_S and the exact identity H_S=(C'_S)^TPC'_S. Therefore rank(pH_S mod p) is at most rank(pP mod p), proving the claim.

Combining (6.3) with the exact principal-minor expansion (5.4) yields the finite certificate

\[
 \boxed{\displaystyle
 c_p(F)\le\max_{S\subseteq J}
 \left[
 \rho_p(S)+\sum_{j\in S}u_j
 +\sum_{\substack{j\in S\\k\notin S}}v_p(z_j-z_k)
 +\sum_{j\notin S}\eta_j
 \right].}
\tag{6.4}
\]

Thus (4.6) is recovered by replacing \(\rho_p(S)\) by \(\min(|S|,r_p)\). The new rank \(\rho_p(S)\) is computed from the explicit polynomial in (5.2). Its definition uses only residue-class counts, that reduced polynomial, and finite linear algebra. The harmonic values remain in the separate, actual quantities \(\eta_j\).

## 7. Filter primes: explicit high-jet vanishing and its scope

Suppose p>7 divides the selector modulus q, so every numerator index is divisible by p and

\[
 \overline W=t^d.
\]

Assume every nonzero negative-square residue class C has \(m_C\ge6\), including classes whose pole multiplicity would otherwise be zero. Thus every root of \(A_p\) occurs in \(\overline D\) at least six times. Then \(A_p^6\) divides \(\overline D\), and (5.2) becomes the polynomial identity

\[
 \boxed{\displaystyle
 \overline U=-\frac{t^d\overline D}{6A_p^6}.}
\tag{7.1}
\]

Its vanishing orders are exactly

\[
 r_C=m_C-6\quad(C\ne0),\qquad r_0=d+m_0.
\tag{7.2}
\]

These are orders of the reduced polynomial U, not assertions about arbitrarily high powers of p in the coefficients of u.

For the selected subset S, put

\[
 q_C=\min(s_C,r_C),\qquad
 t_S=\sum_C(s_C-q_C).
\]

Then the Hermite matrix in (6.2) has the explicit rank bound

\[
 \boxed{\displaystyle
 \rho_p(S)\le
 \min\left(|S|,r_p,
     2t_S+\sum_C(2q_C-r_C)_+\right).}
\tag{7.3}
\]

**Proof.** For distinct classes C,E, the denominator of the divided-difference expression is a unit in the local power-series ring. Its numerator is U(C+x)-U(E+y). Thus a cross-block entry is zero if a<r_C and b<r_E. In a same-class block,

\[
 [x^ay^b]K_{\overline U}(C+x,C+y)
 =\overline U^{[a+b+1]}(C),
\]

which vanishes when a+b+1<r_C. Restrict first to the low indices a<q_C. Cross blocks between them vanish. The q_C by q_C diagonal block has rank at most (2q_C-r_C)_+: its first min(q_C,r_C-q_C) rows are zero. Adding back t_S high indices can increase matrix rank by at most 2t_S. Finally cap by |S| and by the rank bound from Section 6. This proves (7.3). **End of proof.**

For example, if \(s_C\le r_C\) for every class, then

\[
 \rho_p(S)\le\sum_C(2s_C-r_C)_+.
\tag{7.4}
\]

At a unit class with a selection \(s_C\) near \(m_C/2\), its contribution in (7.4) is at most about six, rather than \(s_C\). If \(2s_C\le r_C\) in every class, then \(J_S=0\) and (6.3) improves to the full internal Vandermonde-square valuation with no negative polynomial denominator term.

This is a proved minorwise Smith-layer statement. It is not a repeated-layer assertion and does not remove the remaining cut term in (6.4).

### Entrywise integrality and the harmonic condition

If every nonzero negative-square class has \(m_C\ge8\), and \(d+m_0\ge2\) when the zero class contains poles, then the reductions of U and U' vanish at every pole residue. Hence \(pL_u\) vanishes modulo p, and \(L_u\) is integral.

This does not by itself make B(X) integral. The diagonal part in (5.3) is integral precisely under the additional sufficient inequalities

\[
 v_p(d_j)\ge\eta_j\quad\text{for all }j.
\tag{7.5}
\]

At filter primes one must use \(\eta_j\le7L\) with \(L=\lfloor\log_pK\rfloor\). For unit poles, \(m_C\ge7L+1\) suffices for (7.5), since \(v_p(d_j)\ge m_C-1\). For poles divisible by p, \(v_p(d_j)\ge2d+6\), so \(2d+6\ge7L\) suffices. Together with the preceding polynomial conditions, these imply integrality of the full pole-basis matrix B(X).

The resulting statement is about B, not automatically about the untransformed determinant det G: their change-of-basis determinant can itself have positive p-valuation. Normalization must continue to be handled as in (5.4) or (6.4).

### Why high reduced jets are only one precision layer

Choose any integral lift U_lift of the polynomial in (7.1). The actual polynomial has the form

\[
 U=U_{\rm lift}+pV
\]

with V integral, but its next reduction is not specified by (7.1). Thus

\[
 u=p^{-1}U_{\rm lift}+V.
\]

High vanishing of the first reduction does not impose the same vanishing on V. In particular, it does not license a bound such as \(v_p(K_U(z_j,z_k))\ge r_C-1\) from the reduced root order alone. The extra valuation in (6.3) is justified by an actual determinant and rank argument; further precision layers require further information.

## 8. Method examples: what the finite structure cannot force

The following are examples for general integral polynomial moment functionals and separately assigned pole values. They are not counterexamples for the actual Bernoulli moments or for the actual harmonic numbers. Their purpose is to delimit what follows from geometry, integrality, and the Loewner representation alone.

### A quadratic collision cost with integral diagonal data

Take m nodes \(z_j=c+p\tau_j\) with distinct \(\tau_j\) modulo p, with W=1, and choose

\[
 u(z)=(z-c)^s,\qquad 1\le s<m.
\]

Let the leading diagonal entries have valuation m-1, as D'(z_j) does; p-unit factors such as j^6 do not affect the argument. Then L_u has rank s. Every s by s principal minor is p^{s(s-1)} times a unit: the reduced kernel of Z^s factors through an s by s anti-diagonal coefficient matrix and a Vandermonde. Its normalized valuation is therefore -s(m-s). Every k by k minor with k<s has valuation at least k(s-1), so its normalized cost is at most k(m-s); minors with k>s vanish. No term has a lower valuation than the asserted s-subset terms.

For suitable integral diagonal data b_j, these lowest-valuation terms do not cancel. After multiplication by p^{s(m-s)}, their reduction in (5.4) is

\[
 \sum_{|S|=s}\alpha_S\prod_{j\notin S}(X-\overline b_j),
 \qquad \alpha_S\ne0.
\]

As a polynomial in the b_j, its constant coefficient is a nonzero multilinear polynomial: the monomial indexed by the complement of any fixed s-subset has a unique nonzero coefficient. Such a polynomial cannot vanish on every tuple over the residue field. Hence one can attain exact cost s(m-s), including floor(m^2/4).

The nodes can also be chosen as actual negative squares of positive integers in one p-cluster. Only the distinct scaled residues and valuation-one differences were used.

### An entire numerator-root cost can remain

Take \(W(z)=(z-c)^R\) with \(R\ge1\), and choose nodes \(z_j=c+p\tau_j\) with the \(\tau_j\) nonzero and pairwise distinct modulo p (in particular \(m\le p-1\)). Thus \(v_p(z_j-c)=1\) for every j. Set

\[
 u(z)=(z-c)^m,\qquad b_j=0.
\]

Now each leading diagonal entry has valuation R+m-1. The full Loewner determinant has valuation m(m-1). The constant coefficient of the normalized determinant therefore has valuation exactly -mR. All other coefficients have valuation at least -mR, so the exact cost is mR.

Both choices of u arise from an integral polynomial moment functional: for any monic T, the map from its initial moments to the coefficients of

\[
 \mu\left((T(t)-T(z))/(t-z)\right)
\]

is triangular with unit diagonal after reversing coefficient order. It therefore permits any prescribed integral u of degree less than deg T. This establishes that the examples respect the general polynomial-quotient construction, rather than merely choosing unrelated matrix entries.

These examples show why the remaining collision cut and numerator-root terms cannot be discarded on purely structural grounds. They do not decide whether the actual higher Bernoulli/harmonic precision layers provide additional content.

## 9. Consequence and remaining boundary

The new proved chain is

\[
 \text{actual moments}
 \Longrightarrow -1/(6A_p^6)
 \Longrightarrow \text{reduced denominator and rank }r_p
 \Longrightarrow P=P_{\rm int}+p^{-1}UV
 \Longrightarrow \text{the bounds (4.6) and (6.4)}.
\]

At filter primes, (7.1)--(7.3) give a more specific finite Hermite rank bound and an explicit Smith-layer saving. The actual harmonic diagonal is retained throughout. For p^2>2K, (4.8) gives a finite integer cluster optimization with no lower-cutoff loss in its algebraic validity.

These statements do not prove that the summed cost has an integrable profile at zero. The first-level replacement of |S| by a rank bounded by |S| saves at most h valuation units at a prime; it does not automatically remove terms of quadratic size in the cluster multiplicities. A further theorem must control the actual higher-precision Bernoulli/harmonic blocks, or their resulting Schur complements, strongly enough to remove that tail or meet the remaining budget directly.

No cofinal supply of square-budget certificates, positivity-to-irrationality closure, or new statement that zeta(7) is irrational is asserted here.

## 10. Sources and evidence scope

The retained actual moments, determinant normalization, pole-basis matrix, and earlier mixed-minor method were read in the following project sources at the exact inspected revision:

- [Actual sparse-pole determinant and moment normalization](https://github.com/randogelist/attack-on-stokes/blob/b99a5609705b29ed1a51ceeec735892ad420c31e/Irrationality-snipa/AHVRPNT_ZETA7_SPARSE_POLE_DENSE_ENERGY.txt).
- [Harmonic block separation and the pole-basis pencil](https://github.com/randogelist/attack-on-stokes/blob/b99a5609705b29ed1a51ceeec735892ad420c31e/Irrationality-snipa/ZETA7_PADIC_HARMONIC_BLOCK_SEPARATION.txt).
- [Collision mixed minors and coefficient content](https://github.com/randogelist/attack-on-stokes/blob/b99a5609705b29ed1a51ceeec735892ad420c31e/Irrationality-snipa/ZETA7_COLLISION_MINORS_AND_ENERGY.txt).

The companion local notes `ZETA7_NONFILTER_COST_AND_POLE_RENORMALIZATION.txt` and `ZETA7_SQUARE_BUDGET_AND_HIGHER_PADIC_CONTENT.txt` were also read. In particular, their distinction between polynomial distribution and the full affine rational-pole distribution is preserved. No distribution across a rational pole is assumed in this note: (5.3) retains its exact rational residue instead.

The classical input used in Theorem 2.1 is the denominator congruence from von Staudt--Clausen, already used in those project sources and stated in [NIST DLMF, equation 24.10.1](https://dlmf.nist.gov/24.10#E1). The official statement was opened and checked during this review. The generating functions, finite leading-minor proof, low-rank lift, Hermite ranks, and method examples above are proved explicitly in this note.

An independent read-only review checked the complete paper, including the generating-function signs, the finite leading-Hankel minor, the integral rank lift, the mixed-minor normalization, the actual harmonic diagonal, the integral Newton transformation, the Hasse-jet rank bound, and the scoped method examples. A separate review checked the Newton coefficient-vector identity and the filter-prime jet argument. The general-W scope and the nonzero scaled-residue hypothesis in the second method example were made explicit before freezing. No remaining concrete proof defect was reported in these reviews. These were mathematical/static reviews, not compiler or kernel checks.

This is source-level paper evidence. It is not a prepared or executed Lean theorem, and does not promote any existing native request from UNKNOWN to PASS.
