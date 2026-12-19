# A KING projection bound for numerical odd-zeta density

**19 December 2026 · B-Tier · [Endpoint register](OZDI_KING_PROJECTION_BOUND_B-TIER.txt)**

**Scope update.** The [Hoffman specialization](OZDI_LOGARITHMIC_DENSITY_HOFFMAN.md) applies the full-rank construction in §6 to the actual zeta tuple, using the external independence theorem. The arithmetic question below remains open within the independent KING approach.

This paper proves a bound on the height of the space of linear relations, an obstruction to an earlier coefficient estimate and a conditional density theorem. It also gives a direct route through the Mahler measure of a single primitive polynomial. No conjectural input is used to prove the estimates. The missing arithmetic upper bound is stated in §6.

Fix $0<\rho\le1$ independent of $N$. The only numerical conclusion sought is
$$
\boxed{\displaystyle
\liminf_{N\to\infty}
\frac{\#\{1\le j\le N:\zeta(2j+3)\text{ is transcendental over }\mathbb Q\}}{N}\ge\frac{\rho}{2}.} \tag{T}
$$
In particular the first value counted is $\zeta(5)$. All logarithms are natural.

**CORRECTION:** Charging the linear rank as a multiplier on the log coefficient norm prevents any fixed saving below one. Theorem 2 proves this obstruction. Theorem 1 removes the multiplier.

## 1. Statements and inputs

Let $x_j=\zeta(2j+3)-1$ for $1\le j\le N$. Put $x=(x_j)$ and use the bilinear pairing to define
$$
W=\{a\in\overline{\mathbb Q}^{\,N}:a\cdot x=0\}^{\perp},\qquad
d=\dim W,\qquad u=\operatorname{trdeg}_{\mathbb Q}\mathbb Q(x).
$$
Write $D$ for the degree over $\mathbb Q$ of the field of ratios of the Plücker coordinates of $W$. Write $H$ for their absolute logarithmic projective height, using the maximum norm at every place. The dependence of $d,u,D,H$ on $N$ is implicit. In a number field $K$, $h([z_i])=[K:\mathbb Q]^{-1}\sum_v n_v\log\max_i|z_i|_v$, with normalized absolute values extending the usual ones on $\mathbb Q$ and local degrees $n_v$. The product formula gives invariance under rescaling. If $W$ has full rank its Plücker point has a single coordinate, so $D=1$ and $H=0$.

Equivalently, choose a basis of the span of the numbers $x_j$ over $\overline{\mathbb Q}$ and expand them in that basis. The coefficient rows form a basis for $W$ and $d$ is the number of rows. A basis chosen from the $x_j$ gives real algebraic coefficients by uniqueness under conjugation. Thus the ratio field of $W$ has the distinguished real embedding used below.

Use independent rows $V$ of size $u\times N$, fresh rows $Z,Z'$ of length $N$ and a fresh scalar $X'$, all algebraically independent over $\overline{\mathbb Q}(x)$. For an integer $Q\ge1$ put
$$
T=Vx,\qquad X=(Z+QZ')\cdot x-QX',\qquad
\Delta=[\mathbb Q(V,x):\mathbb Q(V,T)].
$$
Here and below matrix-vector products use column vectors. Let $G(V,T,Z,Z',X,X')$ be any nonzero integer polynomial vanishing at these data. Put $J_G=\log\|\operatorname{coeff}G\|_2$. The norm uses ordinary monomial coefficients, including the coefficients in the free variables. These variables can be taken as formal indeterminates. The construction below gives them a numerical interpretation.

**Theorem 1.** Put $r=\dim_{\overline{\mathbb Q}}\operatorname{span}_{\overline{\mathbb Q}}\{1,x_1,\ldots,x_N\}-u$. Then $1\le r\le d$ and
$$
\boxed{DH\le J_G-\Delta\left(\log Q-\tfrac12\log r\right).} \tag{1}
$$
In particular, choosing $Q=\lceil\exp(\sqrt N)\rceil$ gives
$$
\boxed{D(H+\sqrt N)\le J_G.} \tag{2}
$$

**Theorem 2.** For the rank-dependent scaling $\log Q\ge\sqrt N/d+\tfrac12\log d$, every sequence of admissible relations satisfies
$$
\boxed{\displaystyle\liminf_{N\to\infty}\frac{dJ_G}{N\log N}\ge1.} \tag{3}
$$
Thus the factor $d$ must be removed from the proposed coefficient estimate if that estimate is to have a fixed saving below one.

One sufficient condition for (T) is the existence of a sequence of relations $G_N$, one for every sufficiently large $N$ at the scaling of (2), such that
$$
\limsup_{N\to\infty}\frac{J_{G_N}}{N\log N}\le1-\frac{\rho}{2}. \tag{4}
$$
Section 4 proves the implication and gives a weaker sufficient condition using the unsheared equation. Section 5 allows disjoint short blocks in place of one global relation.

### The KING readouts and the role of OZDI_asym

Use the ordinary [frontdoor coordinates](../Irrationality-operator/Frontdoor/Definitions.lean) with base 2 and one-based digits. Write $q_l=2^{3^{l+1}}+1$ and
$$
U_j(c)=\zeta(2j+1)+\sum_{l\ge1}\frac{c_l}{q_l}\zeta(2j+2l+1),\qquad j\ge1 .
$$
Both digits 1 and 2 are admissible since the weight is positive and at most half the adjacent denominator ratio. Let $c_l\in\{1,2\}$, $c_1=1$, and change only the first digit to 2 in $c^+$. With $U'_j=U_j(c^+)-1/q_1$ one has the exact identity
$$
q_1(U'_j-U_j(c))=x_j.
$$
This holds for every tail. The subtraction of $1/q_1$ accounts for centering.

The [KING](../Irrationality-operator/FRONTDOOR_SPECIALISATION_2/KINGS_THEOREM/README.md) and [Royal Court](../Irrationality-operator/FRONTDOOR_SPECIALISATION_2/ROYAL_COURT_IDENTITIES/CS08_ANALYTICAL_FINAL_CONDITIONAL_CLOSURE.md) constructions motivate selecting independent readouts. Here the required ordinary case follows directly from [OZDI_asym](../OZDI_asym/OZDI_asym/main.lean). The field $K=\overline{\mathbb Q}(x_0,x_1,\ldots)$ with $x_0=\zeta(3)-1$ is countable. For a fixed nonzero polynomial over $K$ on finitely many distinct $U_j$, consider a code at which it vanishes. Let $P$ be its first nonzero homogeneous Taylor term there, of degree $k\ge1$. Changing the first differing digit at $l$ changes the readouts by
$$
\pm q_l^{-1}(\zeta(2j+2l+1))_j+O(q_l^{-3}).
$$
The values are bounded and $q_{l+1}\asymp q_l^3$. After multiplication by $q_l^k$, the change in the polynomial is the evaluation of $P$ on the signed shifted tuple plus $O(q_l^{-1})$. At shift $l$ the indices are $(j-1,0)$. The fixed-test margin $(l+1)^{-2l}$ of OZDI_asym dominates that error eventually. Thus each zero is isolated in the binary cylinder. The zero set is closed in a compact space and is finite. Avoiding countably many polynomials supplies one free family over $K$. Distinct entries can provide every free scalar used above.

The two linked readouts are constrained. For any finite list of indices the algebraic linear relations on $(U,U')$ are exactly $(-a,a)$ with $a\cdot x=0$. Substitute $U'=U+x/q_1$ and use independence over $K$. Their maximal minors are signed repetitions of the old minors and possible zeros, so this pairing preserves the ratio field and the projective height. It supplies no height saving by itself.

## 2. One generic section recovers the height

We take a basis from the branches of a single generic section. Taking one vector from each of $d$ independent sections would charge the full coefficient cost $d$ times.

### The generic equation

The outputs $T$ are independent over $\mathbb Q(V)$. Expand any proposed relation in deviations of $V$ from rows selecting a transcendence basis among the $x_j$. Its lowest nonzero part would give a relation on this basis. Thus $\Delta$ is finite. Write $s=(V,T)$ and let $\xi_\sigma(s)$ be the $\Delta$ conjugate tuples of $x$ over $\mathbb Q(s)$. The last generic linear form separates them, giving the primitive integer equation
$$
\Psi(s,Z,X)=a(s)\prod_{\sigma=1}^{\Delta}(X-Z\cdot\xi_\sigma(s)).
$$
The unsheared relation ideal is generated by $\Psi$ because the first $u$ rows are independent and the last output has the indicated minimal polynomial. The invertible shear gives a factor $\Psi_Q=\Psi(s,Z+QZ',X+QX')$ of $G$ over the integers.

Write $m(P)$ for the mean logarithm of the modulus of $P$ on the unit torus with normalized Haar measure. This is the logarithmic Mahler measure. Put
$$
L(s)=\log|a(s)|+\sum_\sigma\log\max(1,\|\xi_\sigma(s)\|_\infty).
$$
At regular torus points integrate the logarithm of each unsheared linear factor first in a variable of largest coefficient. Jensen's formula gives $\int L\le m(\Psi)$. Next integrate in the unprimed last-row variables of $\Psi_Q$. At their zero vector the polynomial becomes $Q^\Delta\Psi(s,Z',X')$. Iterated Jensen, nonnegativity of the Mahler measure of the integral quotient and Parseval give
$$
\Delta\log Q+\int L(s)\,ds\le\Delta\log Q+m(\Psi)\le m(\Psi_Q)\le m(G)\le J_G. \tag{5}
$$
The integrand $L$ is bounded below by $\log|a|$ and above by the partial Mahler measure of $\Psi$, so it is integrable. The exceptional denominator and discriminant loci have torus measure zero. Since $a$ is nonzero integral, $\int L\ge0$. If $u=0$ there are no parameter variables, and the integral has its constant value.

### Geometry of the section

Use homogeneous coordinates $(1:x)$. Define $W^+$ from the extended list $(1,x)$ by the same annihilator construction as $W$, and write $e=\dim W^+=u+r$. Write $p$ for its Plücker vector normalized at a nonzero coordinate, $K^+$ for the ratio field, $D^+=[K^+:\mathbb Q]$ and $H^+=h([p])$.

Projection away from coordinate zero sends $W^+$ onto $W$. If the rank is unchanged, retain the minors omitting coordinate zero. If it drops by one, the corresponding coordinate axis is contained in $W^+$ and we retain the minors containing zero. Thus $D\mid D^+$ and $H\le H^+$. Also $r\ge1$ because a projective variety of dimension $u$ has linear span of dimension at least $u$. If $u\ge1$, then $r=e-u\le d+1-u\le d$. When $u=0$ all entries are algebraic and $r=d=1$.

Every automorphism of $\mathbb C$ over $\mathbb Q(x)$ fixes the normalized $p$, since it preserves the algebraic linear relations. It follows that $K^+\subset\mathbb Q(x)$. The base $\mathbb Q(s)$ is purely transcendental over $\mathbb Q$, so the branches split into $D^+$ groups of $\Delta/D^+$ branches according to their restrictions $\tau$ to $K^+$.

Let $B_s=(-T\mid V)$ be the $u$ generic hyperplane rows. In each group the vectors $(1,\xi_\sigma)$ span
$$
\tau W^+\cap\ker B_s,\qquad \dim(\tau W^+\cap\ker B_s)=r. \tag{6}
$$
Here all spans in the generic fiber are taken over an algebraic closure of the parameter field.

To prove (6), extend $\tau$ to an automorphism of $\mathbb C$ over $\mathbb Q$. Take the Zariski closure of $[1:\tau x]$ over $\overline{\mathbb Q}$. It is integral, of dimension $u$, and spans $\mathbb P(\tau W^+)$ by its linear relations. The independence argument for $V,T$ works over $\overline{\mathbb Q}$ for this tuple. Its affine incidence equations are $T=V(\tau x)$ at the generic point. Localizing the incidence algebra over the generic parameter field $\overline{\mathbb Q}(s)$ gives a finitely generated domain of transcendence degree zero, hence the finite separable field $\overline{\mathbb Q}(V,\tau x)$. Its geometric points restrict, by the map $x\mapsto\tau x$ fixing the parameters, to branches in the chosen group. A general section misses the locus at infinity, which has dimension at most $u-1$. All branches in the group lie in the right side of (6), since the equations of the linear span are defined over $K^+$. It suffices that the points from the one chosen component span that space.

For clarity, the fact that the section spans follows by successive hyperplane cuts. For a projective integral variety $Y$ and a general hyperplane $l$, the exact sequence
$$
0\longrightarrow\mathcal O_Y\xrightarrow{\ l\ }\mathcal O_Y(1)
\longrightarrow\mathcal O_{Y\cap\{l=0\}}(1)\longrightarrow0
$$
shows that any new linear equation of the section is a multiple of $l$ modulo the old ones, since global regular functions on $Y$ are constant. Bertini's theorem in characteristic zero gives integral general sections until the curve step and reduced points in the last cut. Thus pointwise vanishing suffices. For $u=0$ the component is already a point. This proves (6) and in particular
$$
D^+r\le\Delta. \tag{7}
$$

### Determinants and the product formula

For each $\tau$ contract the exterior vector $\tau p$ by the rows of $B_s$. Write $c_\tau(s)$ for the resulting $r$-vector. These are polynomial Plücker coordinates of (6). Two elementary facts will be used.

* The coordinates of $c_\tau$ have no common nonconstant polynomial divisor. Change coordinates over $\overline{\mathbb Q}$ to make $\tau W^+$ a coordinate space. Up to a constant and invertible coordinate changes these are all maximal minors of a generic $u\times e$ matrix, with $e>u$. They have no common factor. For $u=0$ the vector is constant.
* Every coefficient in these coordinates is zero or a signed coordinate of $\tau p$, and every coordinate of $\tau p$ occurs. In the contraction expansion, an ordered choice of distinct columns for the generic rows determines the monomial uniquely. Each variable has degree at most one. Repeated one-variable Jensen inequalities, selecting either coefficient of a linear polynomial, therefore give
$$
\int\log\max_I|c_{\tau,I}(s)|\,ds\ \ge\ \log\max_I|(\tau p)_I|. \tag{8}
$$

Let $P$ be new indeterminates indexed by the $r$-element column sets. Take $F(s,P)=c\prod_\tau(c_\tau(s)\cdot P)$ primitive integral. The scalar $c$ is rational and may be taken positive, since the product before multiplication by $c$ is Galois invariant. For each rational prime extend its absolute value to the algebraic closure. At this place, multiplicativity of the Gauss maximum norm and the second fact above give $|c|_v\prod_\tau\|\tau p\|_v=1$. The product formula then gives
$$
\log c+\sum_\tau\log\|\tau p\|_\infty=D^+H^+.
$$

Choose $r$ branches forming a basis in each group in (6). Let $\Omega$ be the Galois orbit over $\mathbb Q(s)$ of this simultaneous choice, with $q=|\Omega|$. Use ordered bases to fix signs. For $\omega\in\Omega$ and group $\tau$ let $M_{\omega,\tau}(P)$ be the linear form whose coefficients are the maximal minors of its chosen $r$ rows $(1,\xi_\sigma)$. Then
$$
\mathcal B(s,P)=a(s)^q\prod_{\omega\in\Omega}\prod_\tau M_{\omega,\tau}(P)
=A(s) F(s,P)^q,\qquad 0\ne A\in\mathbb Z[s]. \tag{9}
$$
Indeed, Galois automorphisms relabel the groups and transport the ordered bases, so the left side is invariant. At each prime divisor of $\mathbb Z[s]$, extend the absolute value to the splitting field. The Gauss norm of $\Psi$ gives $|a|\prod_\sigma\max(1,\|\xi_\sigma\|)\le1$. In each simultaneous choice every branch occurs at most once. The ultrametric determinant bound therefore proves integrality. Each chosen minor vector is proportional to $c_\tau$. No nonconstant irreducible polynomial in $s$ over $\overline{\mathbb Q}$ divides every coefficient of $F$ in $P$. Reducing modulo such a polynomial would give a product of nonzero linear forms in a domain, by the first fact about the contraction. Integral primitivity rules out rational primes as well. Hence $F$ is primitive in $P$ over $\mathbb Z[s]$ and $A$ is integral by Gauss's lemma.

For each regular $s$ sum the logarithms of maximum coefficient magnitudes of all linear factors in $P$ in (9), including the scalar. This sum is invariant under rescaling the factors with total multiplier one. By (8) the torus average on the right is at least $m(A)+qD^+H^+$. On the left, Hadamard bounds every $r$-minor by $r^{r/2}$ times the product of row maxima. Each simultaneous choice uses only a subset of the branches. Hence
$$
DH\le D^+H^+\le\int L(s)\,ds+\frac{D^+r}{2}\log r.
$$
Combining (5) and (7) proves (1). For (2) use $\Delta\ge Dr$ and $r(\sqrt N-\tfrac12\log r)\ge\sqrt N$ for $1\le r\le N$. The last inequality is equality at $r=1$ and follows from $\log r\le\sqrt N$ for $r\ge2$.

## 3. Why the rank-weighted budget cannot work

We prove (3) along any subsequence where $dJ_G=O(N\log N)$. This suffices for the lower limit. Under the rank-dependent scaling, (1) and (5) imply
$$
DH\le J_G,\qquad
\Delta\le \frac{dJ_G}{\sqrt N}=O(\sqrt N\log N). \tag{10}
$$

### Large ranks already cost too much

Write $l=u+1$. As a polynomial in the $l$ hyperplane rows, the unsheared $\Psi$ is homogeneous of degree $\Delta$ in each row. Indeed row permutations preserve its principal ideal and the last row has degree $\Delta$. More generally any invertible constant change of rows multiplies $\Psi$ by a nonzero scalar, since the incidence condition is preserved. Here the rows are the coefficient rows together with their outputs. Applying a change in $\operatorname{GL}_{l}(\mathbb Q)$ to both leaves the unsheared incidence ideal invariant. Its generator is therefore multiplied by a unit.

The total degree in any one column is at most $\Delta$. To see this, fix a generic matrix of row variables at rational values. Apply a rational row operation sending that column to a multiple of the first unit vector. Scaling the column by a variable now changes only the first row. The scalar covariance and density of rational specializations give the bound.

Consider the Newton polytope, the convex hull of all monomial exponent vectors of $\Psi$. Take any vertex and regard its exponent vector as an $l$-row matrix. No row pattern repeats more than $\Delta$ times since some column in that pattern is positive and the column total is at most $\Delta$. Row permutations therefore produce at least $l!/\Delta^l$ distinct vertices.

Setting $Z',X'$ to zero exhibits this polytope as a face of the Newton polytope of $\Psi_Q$. The polytope of a product is the Minkowski sum, and a sum has at least as many vertices as either summand. Indeed any exposing functional can be perturbed to expose unique vertices in both summands while preserving the original exposed vertex, and a vertex of the sum has a unique decomposition into summand vertices. Since each nonzero integer coefficient has modulus at least one,
$$
J_G\ge\tfrac12(\log(l!)-l\log\Delta). \tag{11}
$$
If $d\ge N^{2/3}$, then $u=e-r\ge d-\Delta$ by (7). Thus $l\ge d/2$ eventually and $\log(l/\Delta)\ge(\tfrac16-o(1))\log N$. Equation (11) gives $J_G\gg d\log N$, contradicting $dJ_G=O(N\log N)$. We can therefore assume $d<N^{2/3}$.

### A determinant estimate for decreasing numbers

Let $f_0,\ldots,f_{b-1}$ be integer linear forms in the $N$ coordinates, each with coefficient sum in absolute value at most $M\ge1$. Suppose $y_j=f_j(x)$ are positive and decreasing. Write $g_j=\log(y_j/y_{j+1})$ for $0\le j<b-1$. There is a set $S$ of at most $d-1$ gaps such that
$$
\boxed{\displaystyle
D(H+d\log M)\ge
\sum_{j\notin S} g_j-b\log d.} \tag{12}
$$

Restrict the forms to $W$. Scan from right to left, keeping each form that increases the rank of the suffix. This gives a basis of the span of all restricted forms. Complete to a basis of $W^*$ with fixed coordinate forms. The final index $b-1$ is kept because $y_{b-1}>0$ and $x$ belongs to the complex span of $W$. Let $S$ consist of the other kept indices.

Starting with this full basis, scan again from right to left. At a kept index retain the corresponding form. At a skipped index $j$ express its restriction in the current basis for the strict suffix. This suffix basis consists of forms with indices $i>j$, since earlier exchanges have only changed that suffix. Evaluating at $x$ shows that at least one coefficient has modulus at least $y_j/(d\,y_{j+1})$. Replace the corresponding form by $f_j$. The absolute full determinant is multiplied by that coefficient's modulus, and the span of the processed suffix is preserved. The kept forms still to be processed remain independent modulo the processed suffix.

The logarithm of the final-to-initial determinant ratio is at least the right side of (12). Both determinants are integer linear forms in the same Plücker coordinates of $W$, with coefficient sums at most $M^d$ by multilinearity. Normalize a nonzero Plücker coordinate to one. The product formula applied to the initial determinant bounds the log ratio at the chosen embedding by $D(H+d\log M)$, using the ultrametric inequality at finite places and the ordinary triangle inequality at infinity. This proves (12). Concretely, at the distinguished real place bound the numerator by $M^d$ times the Plücker maximum and use the product formula on the denominator. At the other archimedean places use this same inequality for the denominator, and at finite places omit $M^d$.

### The ordinary tail forces $d=O(\log N)$

Take $a=\lceil(\log N)^2\rceil$ and use the coordinates $y_j=x_{1+ja}$ up to $N$. The Dirichlet series starts at $n=2$, so $y_{j+1}\le4^{-a}y_j$. Equation (12) with $M=1$ and $b=\lfloor(N-1)/a\rfloor+1$ gives
$$
DH\ge(b-d)a\log4-b\log d=(\log4-o(1))N .
$$
Here $da=o(N)$ by $d<N^{2/3}$. Now (10) and the bounded rank-weighted budget imply $d=O(\log N)$.

### Positive cancellation supplies the missing logarithm

Put
$$
b=\left\lfloor\frac{\sqrt N}{(\log N)^4}\right\rfloor,\qquad
R=N-b+1,\qquad
P_j(t)=\prod_{n=2}^{j+1}(1-n^2t)\quad(0\le j<b).
$$
Use the coefficients of $P_j$ as an integer linear form on $x_R,\ldots,x_{R+j}$. The resulting number is
$$
y_j=\sum_{n\ge j+2} P_j(n^{-2})n^{-2R-3}.
$$
Every surviving term is positive. Passing to $j+1$ removes the first term and decreases all remaining terms. The coefficient sums are at most $M=\prod_{n=2}^{b}(1+n^2)$ with $\log M=O(b\log b)$.

At the first surviving integer $j+2$, the polynomial value is at least $(j+2)^{-2j}$ by clearing denominators. Also $y_{j+1}\le(j+3)^{-2R}$ since the surviving factors are at most one and $\sum_{n\ge2}n^{-3}<1$. Thus
$$
g_j\ge2R\log\frac{j+3}{j+2}-(2j+3)\log(j+2).
$$
The main terms decrease with $j$. Omitting at most $d-1$ of them therefore leaves at least $2R\log((b+1)/(d+1))$. By (12),
$$
DH\ge 2R\log\frac{b+1}{d+1}
-O\big(b^2\log b+b\log d+Ddb\log b\big).
$$
Since $D\le\Delta=O(\sqrt N\log N)$ and $d=O(\log N)$, the last error term is $O(N/\log N)$ and all errors are $o(N\log N)$. The main term is $(1-o(1))N\log N$. We conclude that
$$
dJ_G\ge J_G\ge DH\ge(1-o(1))N\log N,
$$
as required.

## 4. A direct density estimate using the primitive equation

The density argument can avoid the cost of the full linear span. It uses only the generic equation and (5) from §2. In particular it does not require the geometric section argument or the rank obstruction.

Let $A$ be the set of indices $1\le j\le N$ at which $x_j$ is algebraic, let $a_N=|A|/N$, and put $Y=[1:(x_j)_{j\in A}]$. Define $f=[\mathbb Q(x_j:j\in A):\mathbb Q]$, taking $f=1$ for an empty list. The set $A$ is used only in the proof. Neither the definition of $\Psi$ nor the final test requires knowing $A$.

### Removing the cost of scaling

The field of these algebraic coordinates embeds in $\mathbb Q(V,x)$ and the parameter field is purely transcendental. Hence $f\mid\Delta$. We claim
$$
\boxed{\Delta h(Y)\le\int L(s)\,ds\le m(\Psi)\le J_G-\Delta\log Q.} \tag{13}
$$
Keep only $X$ and the entries $Z_A$ of the last row of $\Psi$, setting the remaining entries of $Z$ to zero. This does not annihilate the leading coefficient. If
$$
F_A(X,Z_A)=c_A\prod_\tau(X-Z_A\cdot\tau x_A)
$$
is the primitive integral polynomial over the $f$ embeddings, with $c_A>0$, then the specialization is $a(s)c_A^{-\Delta/f} F_A^{\Delta/f}$. Gauss's lemma shows that $a(s)c_A^{-\Delta/f}$ is integral. Thus $m(a)\ge(\Delta/f)\log c_A$. At the archimedean places each restriction $\tau$ occurs $\Delta/f$ times, and the maximum over the full tuple dominates the maximum on $A$. At the finite places multiplicativity of the Gauss norm gives the contribution $\log c_A$ to $f h(Y)$. Combining these proves (13), including when $A$ is empty.

### Sparse cancellation in a short block

We use a block starting at $R$ with length at most $b$, where
$$
2\le b\le\frac{\sqrt N}{\log N},\qquad R\ge \frac{3N}{\log N}.
$$
Let $I$ be any $h\ge2$ offsets in this block and set
$$
q=\lfloor h/2\rfloor,\qquad U=h(q+1)^{2(b-1)},\qquad M=b^{2b}.
$$
Map each vector $z\in\{0,\ldots,U\}^{I}$ to the $q$ integers
$$
\sum_{i\in I}z_i n^{2(b-1-i)},\qquad n=2,\ldots,q+1.
$$
Each is between $0$ and $U^2$. Since $(U+1)^h\ge(U+1)^{2q}>(U^2+1)^q$, subtracting two inputs with equal outputs gives a nonzero polynomial $P(t)=\sum_{i\in I}u_i t^i$ with integer coefficients, $\|u\|_1\le hU\le M$, and $P(n^{-2})=0$ at the listed nodes.

Let $n_0\ge2$ be the first integer with $P(n_0^{-2})\ne0$. By the degree bound and clearing denominators,
$$
q+2\le n_0\le b+1,\qquad |P(n_0^{-2})|\ge n_0^{-2(b-1)} .
$$
For $F=\sum_{i\in I}u_i x_{R+i}=\sum_{n\ge n_0}P(n^{-2})n^{-2R-3}$ the first term has magnitude at least $n_0^{-2R-1-2b}$. The later terms have total magnitude at most $M(n_0+1)^{-2R-1}$ by $\sum_{n\ge2}n^{-2}<1$. Their ratio to the first is at most
$$
\exp\left(4b\log(b+2)-\frac{2R+1}{b+2}\right)\le e^{-\sqrt N}
$$
for large $N$. Indeed $b+2\le2b\le\sqrt N$, so the positive term is at most $2\sqrt N$ and the subtracted term is at least $3\sqrt N$. Thus the linear form cannot vanish. Using $\sum_{n\ge2}n^{-3}<1$ gives
$$
0<|F|\le M(q+2)^{-2R}. \tag{14}
$$

When all selected entries are algebraic, the product formula for $F$ at the specified real embedding gives
$$
-\log|F|\le f h(Y)+(f-1)\log M.
$$
Indeed at the other archimedean places use the coefficient sum and at finite places integrality. The coordinate 1 in $Y$ makes the omitted local height nonnegative. By (13)–(14) we get the block inequality
$$
\boxed{2R\log(q+2)\le \frac f\Delta m(\Psi)+2fb\log b
\le m(\Psi)+2\Delta b\log b.} \tag{15}
$$
This argument also applies if $\Psi,\Delta,f$ are computed only for the block, with $N$ still the ambient scale.

### Counting the algebraic positions

**Theorem 3.** Suppose $\Delta=\Delta_N=o(N)$ for the prefix, and set
$$
S_N=\min(\sqrt N,N/\Delta_N),\quad L_N=\log S_N.
$$
For all sufficiently large $N$,
$$
\boxed{\displaystyle
a_N\le\frac{m(\Psi_N)}{2N L_N}
 +\frac{2\log L_N+\log 12+3}{L_N}.} \tag{16}
$$
In particular, one sufficient arithmetic condition for (T) is
$$
\boxed{\displaystyle
\Delta_N=o(N),\qquad
\limsup_{N\to\infty}\frac{m(\Psi_N)}{2N\log S_N}\le1-\frac{\rho}{2}.} \tag{17}
$$

To prove (16), abbreviate $S=S_N$, $L=L_N$, and take $b=\lfloor S/(3L)\rfloor$. Since $S\to\infty$, eventually $S/(6L)\le b\le\sqrt N/\log N$ by monotonicity of $S/\log S$, and $2\Delta b\log b\le2N/3$. When $a_N<5/L$, (16) holds immediately for large $L$. Otherwise the suffix after $\lfloor(a_N-2/L)N\rfloor$ contains at least $2N/L$ algebraic positions. Partition into disjoint blocks of length $b$ with a possible shorter last block. There are at most $N/b+1$ blocks. Some block contains $h\ge b/L$ algebraic positions, since otherwise the total would be less than $(N+b)/L\le2N/L$.

Its start satisfies $R/N\ge a_N-2/L\ge3/L$. Also $q+2\ge h/2\ge S/(12L^2)$ and $h\ge2$ eventually. Thus (15) gives
$$
\frac{m(\Psi_N)}{2NL}
\ge \frac RN\left(1-\frac{2\log L+\log 12}{L}\right)-\frac{1}{3L}
\ge a_N-\frac{2\log L+\log 12+3}{L}.
$$
This proves (16). Since translation by one preserves algebraicity, the fraction in (T) is $1-a_N$. Taking the upper limit proves (T) under (17).

In particular (4) implies (17). By (5), $\Delta_N\sqrt N\le J_{G_N}=O(N\log N)$, so $\Delta_N=O(\sqrt N\log N)$ and $2L_N=\log N+O(\log\log N)$. Moreover $m(\Psi_N)\le J_{G_N}-\Delta_N\log Q\le J_{G_N}$. This proves the claimed implication without requiring any new uniformity in OZDI_asym.

## 5. An alternative using only disjoint blocks

Take $b=\lfloor\sqrt N/\log N\rfloor$. For each sufficiently large $N$ consider pairwise disjoint blocks $B=[R,R+b-1]$ in $[1,N]$ with $R\ge3N/\log N$. Use the primitive equation and projection degree of the $b$ entries in the block. Call a block admissible if
$$
m(\Psi_B)+2\Delta_B b\log b\ \le\ R(\log N-6\log\log N). \tag{18}
$$
Let $C_N$ be the maximum number of indices covered by such a disjoint family, with zero allowed. Then
$$
\boxed{\displaystyle
1-a_N\ge\frac{C_N}{N}\left(1-\frac{1}{\log N}\right)
\quad\text{for all sufficiently large }N.} \tag{19}
$$

Indeed if an admissible block had $h\ge b/\log N$ algebraic entries, then $q+2\ge\sqrt N/(4(\log N)^2)$ eventually. Equation (15) would give a lower bound $R(\log N-4\log\log N-2\log4)$ on the left side of (18), strictly above its right side. Hence each block loses fewer than $b/\log N$ positions to algebraicity. Disjointness gives (19). Consequently $\liminf C_N/N\ge\rho/2$ suffices for (T). This condition permits arbitrary costs outside the covered blocks.

One can certify (18) by any relation $G_B$ at the block projection with $Q=\lceil e^{\sqrt N}\rceil$ and $J_{G_B}\le R(\log N-6\log\log N)$. Indeed $2b\log b\le\sqrt N$ and (5) absorbs this cost. The block criterion gives the numerical conclusion directly. It makes no claim about the full prefix height.

## 6. Calibration and open arithmetic

For a model tuple of $N$ algebraically independent numbers we have $d=u=N$, $D=\Delta=1$ and $H=0$. Take $G$ to be the determinant with first $N$ rows $(V,T)$ and last row $(Z+QZ',X+QX')$. The squared coefficient norm is exactly $(N+1)!(1+Q^2)$ from two disjoint determinant expansions. For $Q=\lceil e^{\sqrt N}\rceil$,
$$
J_G=(\tfrac12+o(1))N\log N.
$$
This checks the revised scale at full rank. It supplies no independence premise for the zeta tuple.

**WX-KPB-01.** For the actual numerical coordinates, prove the arithmetic estimate (17) for a fixed positive $\rho$, or obtain the coverage in (19) with lower fraction at least $\rho/2$. These are alternative sufficient routes to (T). The existence of some integer relation follows from the generic projection. The required upper bound on its complexity is open. The fixed-test result allows its cutoff to depend on the polynomial. That quantifier cannot control the new relation at each larger prefix.

**Evidence boundary.** This is a paper proof. The section argument uses Bertini's theorem in characteristic zero. The direct density argument in §§4–5 uses the generic equation, Jensen's formula, the product formula, the Dirichlet series and finite counting. The existing [Lean receiver](../OZDI_asym/OZDI_asym/NumericalDensity.lean) assumes positivity and `WindowInput ρ`. The criteria here imply the same numerical conclusion on paper, without constructing that Lean input. No new Lean verification, final certification or unconditional lower density is asserted.
