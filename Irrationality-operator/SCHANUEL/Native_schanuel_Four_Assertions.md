# Native_schanuel · A common trace test for the four arithmetic assertions

**CONJECTURE_TEST · Research discussion · 19 December 2026**

## Result and boundary

Write $P=\pi$, $q=e^\pi$, $k=\overline{\mathbb Q}$, and take algebraic closures inside $\mathbb C$. Define

$$
K=\operatorname{acl}\mathbb Q(P,q),\qquad B=\mathbb QP+\mathbb Q iP.
$$

The length-two test asks whether $v,w=e^v\in K$ forces $v\in B$. Section 1 derives the equivalence with four arithmetic assertions and explains how the test arises from regular exponential systems.

The following field and operator are fixed for every candidate.

$$
M=\mathbb Q(P,\mu_\infty,q^{\mathbb Q}),\qquad
T(x)=\frac{\operatorname{Tr}_{M(x)/M}(x)}{[M(x):M]}\quad(x\in K).
$$

Here $\mu_\infty$ denotes all roots of unity and $q^r=e^{rP}$ for $r\in\mathbb Q$. The extension $K/M$ is algebraic. Trace transitivity makes $T$ an $M$-linear projection, computable algebraically in any finite intermediate extension containing $x$ once its field data are given.

**Trace dichotomy, proved below.** For every $v,w=e^v\in K$ exactly one of the following holds.

| Input | Trace on rational times $t$ |
|---|---|
| $v\in B$ | $T(e^{tv})=e^{tv}$ for every $t\in\mathbb Q$ |
| $v\notin B$ | $T(e^{tv})=0$ for every sufficiently small nonzero $t\in\mathbb Q$ |

The second row has an explicit denominator bound depending only on a polynomial presentation of $w$ over $\mathbb Q(P,q)$. For every sufficiently large prime $p$, the degree of $e^{v/p}$ over $M(w)$ is exactly 1 in the first case and $p$ in the second.

**One open estimate would close all four assertions.** It suffices to show, for every actual pair $v,w=e^v\in K$, that

$$
\boxed{\liminf_{\substack{t\to0\\t\in\mathbb Q^\times}}
       |T(e^{tv}-1)|<1.}
\tag{A}
$$

In fact the limit is always either zero or one. Deciding which branch applies to every numerical exponential pair remains open. Section 5 gives an independent formulation through a centered derivative and a Mangoldt series. Section 6 explains why ordinary continuity cannot supply (A).

## 1. How one test covers the four assertions

Let $K_P=\operatorname{acl}\mathbb Q(P)$, $K_q=\operatorname{acl}\mathbb Q(q)$, $\mathcal D(F)=\{v\in F:e^v\in F\}$ and $G(F)=F^\times\exp(F)$. Nesterenko gives algebraic independence of $P,q$, so $K_P\cap K_q=k$.

The equality $\mathcal D(K)=B$ is equivalent to the conjunction of the following four assertions.

| Assertion | How $\mathcal D(K)=B$ supplies it |
|---|---|
| $\mathcal D(K_P)=\mathbb Q iP$ | An output $\zeta q^r$ with $\zeta\in\mu_\infty$ belongs to $K_P$ only for $r=0$. |
| $\mathcal D(K_q)=\{0\}$ | No nonzero element of $B$ belongs to $K_q$. |
| $G(K_P)\cap G(K_q)=k^\times\exp(k)q^{\mathbb Q}$ | An equality $a e^f=b e^g$ across the fields gives $v=f-g$ and $w=b/a$. Then $v\in B$ forces $g\in k$ and $a\in k^\times$. |
| Every actual pair separates | For $v=rP+siP$ the factors are $v=(rP+siP)+0$ and $w=e^{siP}q^r$. |

Here separation means $v=f+g$ and $w=ab$ with $f,a$ in $K_P$ and $g,b$ in $K_q$. In the third row $a,b$ are nonzero. The reverse inclusion of the intersection formula follows from $q^r=e^{rP}$. For the reverse implication from the four assertions, separation gives $e^f/a=b/e^g$. Write it as $c e^d q^r$ with $c\in k^\times$, $d\in k$, $r\in\mathbb Q$. Then $f-d-rP\in\mathcal D(K_P)$ and $g+d\in\mathcal D(K_q)$, giving $v\in B$.

Thus (A) deals with the common exponential pair directly. It requires no individual choice of a separation.

### Why this is the length-two test

Call a tuple $x$ of length $m$ **regular** if $m$ rational polynomials $R_j(X,Y)$ vanish at $(x,e^x)$ and their composite Jacobian is invertible. Its entries are

$$
\left(\partial_{X_i}R_j+e^{x_i}\partial_{Y_i}R_j\right)(x,e^x).
$$

Write $\operatorname{LI}_{\mathbb Q}$ for rational linear independence. The length-two test requires that every regular pair satisfy

$$
\operatorname{LI}_{\mathbb Q}(x_1,x_2,iP)
\ \Longrightarrow
\operatorname{LI}_{\mathbb Q}(x_1,x_2,iP,P).
$$

This test is equivalent to $\mathcal D(K)=B$. First suppose the test fails. Put $L=\mathbb Q(x,e^x)$. The two ordinary gradients of the relations are independent because their restrictions give the invertible composite Jacobian. They give two independent relations among the four coordinate differentials in $\Omega_{L/\mathbb Q}$, so $\operatorname{trdeg}_{\mathbb Q}L\le2$. The failure expresses $P$ as a rational combination of $x_1,x_2,iP$. Since $i$ is algebraic and $e^{iP}=-1$, solving for $P$ and clearing denominators in the exponential identity show that $P,q$ are algebraic over $L$. Nesterenko gives $\operatorname{acl}L=K$. At least one $x_j$ lies outside $B$ by independence of $x_1,x_2,iP$. It gives an extra pair. This failure would also contradict classical Schanuel for the triple $x_1,x_2,iP$.

Conversely take $v\in\mathcal D(K)\setminus B$, put $w=e^v$, and consider $x=(P,v)$. If the composite gradients of all rational polynomial relations at $(P,v,q,w)$ failed to span two dimensions, they would have a common nonzero null vector $(a,b)$ over $L=\mathbb Q(P,v,q,w)$. The assignment

$$
\delta P=a,\qquad \delta v=b,\qquad
\delta q=aq,\qquad \delta w=bw
$$

annihilates the relation ideal, so it defines a derivation on $L$. We have $a\ne0$ because $L$ is algebraic over $\mathbb Q(P,q)$ in characteristic zero. The derivation $\delta/a$ therefore agrees on $L$ with $D$ of Section 5. This gives $Dw/w-Dv=0$, which implies $v\in B$ by the independent argument in that section. Hence two relations have invertible composite Jacobian. The resulting regular pair $(P,v)$ violates the test since $P,v,iP$ are independent and appending $P$ repeats a coordinate.

The length counts the entries of the regular pair. The universal conjecture concerns arbitrary tuples of every finite length.

## 2. A finite bound from the KINGS degree argument

The [KINGS arithmetic register, AR06](https://github.com/randogelist/attack-on-stokes/blob/35696c38b04b6d9f3c776cc426c796ffdcbce3ef/the-end-of-numbertheory-ascention-to-transcention/B-Tier-Arithmetic-and-Field-Dynamics.txt#L262-L299) controls rational powers through finiteness of denominators in a number field. In the present problem $P$ and $q$ are transcendental. We first use divisor orders to handle nonconstant functions, then heights for the algebraic constants. Section 3 controls the further passage to all cyclotomic and rational-power levels.

Let

$$
F=\mathbb Q(P,q,w),\qquad
R(P,q,w)=0,\qquad 0\ne R\in\mathbb Z[X,Y,Z].
$$

Set $d=\deg_Z R\ge1$, let $L$ be the maximum total $X,Y$ degree of its coefficients in $Z$, and put $H=\log\|R\|_1$ using the sum of absolute integer coefficients. Then $[F:\mathbb Q(P,q)]\le d$. Every algebraic number in $F$ has degree at most $d$ over $\mathbb Q$, since adjoining independent indeterminates preserves its degree.

For an explicit, deliberately loose bound write

$$
N_d=d(2\cdot6^d+1)^{d+1},\qquad
J=\max\{1,\,2d^2 L,\,N_d d H\},\qquad
N_*=2d^2J.
$$

### Divisor orders

Take the normalization of the projective plane over $\mathbb Q$ in the finite function field extension $F/\mathbb Q(P,q)$. For each prime divisor on this normal projective surface write $\nu$ for its integer order. Its restriction to the plane is multiplied by a ramification index at most $d$. For every such divisor,

$$
|\nu(q)|\le d,\qquad |\nu(w)|\le dL.
$$

The first bound is immediate from the zero and pole lines of the coordinate $q$. For the second, a finite plane divisor gives orders of nonzero coefficient polynomials between $0$ and $L$ before ramification. At the line at infinity they are between $-L$ and $0$. The lowest order in the relation $R(P,q,w)=0$ occurs at least twice. Subtracting these two orders and dividing by the nonzero difference of the powers of $w$ gives the bound.

Fix one divisor $\nu_0$ over the line $q=0$ and put

$$
a=\nu_0(q)>0,\qquad c=\nu_0(w),\qquad U=w^a q^{-c}.
$$

Every prime divisor satisfies $|\nu(U)|\le2d^2 L$. If $U$ is nonconstant at least one such order is nonzero. Indeed a rational function with trivial divisor on a normal projective variety is an algebraic constant.

An exact observation about the chosen numerical exponential is

$$
\boxed{U\text{ is a root of unity}\quad\Longleftrightarrow\quad v\in B.}
$$

If $U$ has order $b$, then $abv-bcP\in2\pi i\mathbb Z$. Conversely, if $v=rP+siP$ for rational $r,s$, take integer powers to see $c=ra$ and $U$ torsion.

### Constant heights

If $U$ is algebraic, let $t=q^{1/a}$ and $\beta=w t^{-c}$. Thus $\beta^a=U$ and $\beta$ is algebraic. Since $P,t$ are algebraically independent over $k$, the identity $R(P,t^a,\beta t^c)=0$ is an identity of Laurent polynomials in $P,t$. At least one coefficient polynomial in the formal variable replacing $\beta$ is nonzero. Indeed, for each fixed $Z$-degree the substitution is injective on the original $X,Y$ monomials. Each such coefficient has integer coefficient sum in absolute value at most $\|R\|_1$.

The usual Mahler measure bound for a root of an integer polynomial gives $h(\beta)\le H$ for absolute logarithmic Weil height. Therefore $h(U)\le dH$.

Every nonzero algebraic number $\gamma$ of degree at most $d$ which is not torsion satisfies $h(\gamma)>1/N_d$. To check the crude constant, a primitive minimal polynomial of degree at most $d$ for a number of height at most 1 has all coefficients bounded by $2^d e^d<6^d$. There are at most $N_d$ possible roots of all such polynomials, including repetitions in the count. If $h(\gamma)\le1/N_d$, the $N_d+1$ distinct powers $\gamma^j$, $0\le j\le N_d$, contradict this bound.

## 3. Descent through the radical and cyclotomic extensions

We prove the stronger intermediate assertion

$$
\boxed{v\notin B,\quad n>N_* \quad\Longrightarrow\quad e^{v/n}\notin M(w).}
\tag{D}
$$

Suppose conversely that $z=e^{v/n}\in M(w)$. For some multiple $m$ of $n$ it belongs to $L_m(q^{1/m})$, where $L_m=F(\mu_m)$. The Galois group of this extension over $L_m$ is cyclic and acts on $q^{1/m}$ through a faithful character into $\mu_m$. Since $z^m=w^{m/n}\in F$, the group acts on $z$ by another character. Every such character is a power of the faithful one. Hence, for an integer $j$ and $\beta\in L_m^\times$,

$$
z=\beta (q^{1/m})^j,\qquad
\beta^m=w^{m/n}q^{-j}\in F.
$$

For $\sigma\in\operatorname{Gal}(L_m/F)$ write $a_\sigma$ for the exponent of its action on $\mu_m$ and $c_\sigma=\sigma\beta/\beta\in\mu_m$. The Galois group is abelian, so comparison of $\sigma\tau\beta$ and $\tau\sigma\beta$ gives

$$
c_\tau^{a_\sigma-1}=\frac{\tau c_\sigma}{c_\sigma}.
$$

Thus $\beta^{a_\sigma-1}/c_\sigma\in F$. Put

$$
g=\gcd(m,\{a_\sigma-1\}_\sigma).
$$

Bézout and $\beta^m\in F$ give $\beta^g=b\xi$ with $b\in F^\times$ and $\xi\in\mu_m$. All $g$th roots of unity are fixed by the Galois group, so $\mu_g\subset F$ and $\varphi(g)\le d$. The elementary inequality $\varphi(g)^2\ge g/2$ gives $g\le2d^2$. For the inequality, expand the ratio $\varphi(g)^2/g$ as the product of $p^{a-2}(p-1)^2$ over prime powers exactly dividing $g$. Only the factor at 2 can be less than one.

Now $b^m=w^{gm/n}q^{-jg}$ and $m\nu_0(b)=cgm/n-ajg$. Consequently we obtain an equality in the original finite extension $F$.

$$
\boxed{(b^a q^{-\nu_0(b)})^m=U^{gm/n}.}
$$

If $U$ is nonconstant, take a divisor $\nu$ of nonzero order on $U$. The integer $\nu(b^a q^{-\nu_0(b)})=g\nu(U)/n$ is nonzero. Therefore $n\le g|\nu(U)|\le 2d^2J$.

If $U$ is a nontorsion algebraic constant, $b^a q^{-\nu_0(b)}$ is also a nontorsion algebraic constant in $F$, and

$$
\frac1{N_d}<h(b^a q^{-\nu_0(b)})=\frac gn h(U)\le\frac{g dH}{n}.
$$

Again $n\le2d^2J$. The remaining case, torsion $U$, is exactly $v\in B$. This proves (D). The large constant is an explicit bound for this proof, with no optimality claim.

### From descent to the trace dichotomy

Let $t=l/n$ in lowest terms with $n>N_*$. If $v\notin B$ then $e^{tv}$ is outside $M(w)$ by (D) and Bézout applied to $l,n$. Its $n$th power is in $M(w)$ and all roots of unity are present. Its conjugates over $M(w)$ form a coset of a nontrivial finite group of roots of unity, whose sum vanishes. Trace transitivity gives $T(e^{tv})=0$. Every nonzero rational $t$ with $|t|<1/N_*$ has denominator greater than $N_*$.

If $v\in B$ then $e^{tv}\in M$ for every rational $t$. This proves the first table. For a prime denominator $p>N_*$, the nontrivial cyclic group above has order $p$, proving the claimed degree dichotomy.

## 4. A single finite Gram test

A candidate may be tested with one integer $N>\max(1,N_*)$. Put $z=e^{v/N^2}$ and define

$$
G_N(j,l)=\frac{T(z^{j-l})}{z^{j-l}},
\qquad 0\le j,l<N.
$$

This is a positive semidefinite Hermitian Gram matrix. An embedding fixing $M$ can change the modulus of $w$, so for positivity use the embeddings fixing $M(w)$ instead. The normalized trace over $M(w)$ gives the Gram matrix of the vectors with coordinates $(\sigma(z)/z)^j$, with the uniform measure on these embeddings, since $\sigma(z)/z$ is then a root of unity. The exact calculation below shows that this matrix coincides with $G_N$.

For $j\ne l$ the reduced denominator of $(j-l)/N^2$ exceeds $N$. Both normalized traces give the same matrix.

$$
G_N=
\begin{cases}
\mathbf 1\mathbf 1^*,&v\in B,\\
I_N,&v\notin B.
\end{cases}
$$

In particular the remaining assertion is equivalent to **singularity of one such matrix per genuine pair**. A single nonzero off-diagonal entry suffices. Another equivalent test is $[M(w,e^{v/p}):M(w)]<p$ for one prime $p>N_*$. The trial bound uses $R$ only and does not presuppose whether the pair is exceptional.

Both matrices are positive semidefinite. The matrix of an extra pair is positive definite, so positivity alone cannot establish the required loss of rank.

## 5. P-admission and a single Mangoldt residue

This section uses the distinction between an analytic tangent and a tangent preserving arithmetic relations in the [P-admission audit](https://github.com/randogelist/attack-on-stokes/blob/35696c38b04b6d9f3c776cc426c796ffdcbce3ef/DAI/P_ADMISSION_ZARISKI_TANGENT_SHIFT_CRITERION.md). We adapt its directional-derivative calculation to our own field. We do not assume the zeta admission hypothesis.

Allow any $v,w\in K$, $w\ne0$, before testing $w=e^v$. Use the unique derivation

$$
DP=1,\qquad Dq=q,\qquad D|_k=0,
\qquad C=\frac{Dw}{w}-Dv,\qquad \kappa=DC.
$$

Write $V(t),W(t)$ for the local algebraic branches through $v,w$ along $(P+t,q e^t)$. Such branches exist because a finite extension containing $v,w$ has a separable primitive element and $P,q$ are algebraically independent. Nonzero discriminants and denominators remain nonzero at this point. Shrink the disk so $W$ has no zeros. Analytic differentiation represents $D$ along this curve.

Define

$$
F(t)=W(t)e^{-V(t)},\qquad
J(t)=\frac{F(t)F(-t)}{F(0)^2}-1.
$$

Then $F'(0)/F(0)=C$. Since its logarithmic derivative has derivative $\kappa$ at zero, symmetry gives

$$
J(t)=\kappa t^2+O(t^4).
$$

For an **actual pair** $w=e^v$, the following conditions are equivalent.

$$
v\in B\ \Longleftrightarrow\ C\in k
\Longleftrightarrow\ \kappa=0
\ \Longleftrightarrow\ J\equiv0.
$$

Here is a direct proof. The constants of $D$ are exactly $k$. Indeed Ax's differential theorem applied to $(P,q)$ gives transcendence degree at least two over the constants, and $K$ already has transcendence degree two over $k$. Thus $DC=0$ is equivalent to $C\in k$.

Suppose $C\in k$ and let $u=v+CP$. Then $Du=Dw/w$. Ax's theorem applied to $(P,q),(u,w)$ forces $Du=r\in\mathbb Q$. Otherwise $DP=1,Du$ would be rationally independent, requiring transcendence degree at least three over the constants. Hence $u=rP+c$ and $w=dq^r$ for some $c\in k$, $d\in k^\times$. Now $v-rP=c-CP$ and $iP$ are logarithms of $d$ and $-1$. If they were rationally independent, Baker's theorem would make them independent together with $1$ over $k$, contrary to $v-rP=c-CP$. Therefore $v\in B$. Conversely, $v=rP+siP$ with $r,s\in\mathbb Q$ gives $C=-si$.

When $C\in k$, the logarithmic derivative is constant along the local branch, so the two factors cancel after centering. Conversely $J\equiv0$ forces $\kappa=0$ by the Taylor expansion. The legitimate input $v=iP$ has $C=-i$, which explains why requiring the first derivative to vanish would exclude a permitted period direction.

The [Mangoldt moment construction](https://github.com/randogelist/attack-on-stokes/blob/35696c38b04b6d9f3c776cc426c796ffdcbce3ef/DAI/P_ADMISSION_MANGOLDT_MOMENT_HVR_DERIVATION.md) suggests the following transform. Choose $n_0$ so $1/n$ lies inside the disk for all $n\ge n_0$ and put

$$
\mathcal M(s)=\sum_{n\ge n_0}\Lambda(n)n^{1-s}J(1/n)
\qquad(\Re s>0).
$$

Subtracting the leading Taylor term yields

$$
\mathcal M(s)=-\kappa\,\frac{\zeta'(1+s)}{\zeta(1+s)}
              +H_0(s),
\qquad H_0\text{ holomorphic for }\Re s>-2.
$$

Indeed the remaining coefficients are $O(\Lambda(n)n^{-3})$ before the factor $n^{-s}$, and the finitely many omitted terms are entire. Consequently

$$
\boxed{\operatorname{Res}_{s=0}\mathcal M(s)=\kappa.}
$$

For a genuine pair and any integer $N>\max(1,N_*)$ this supplies the equivalence

$$
\det G_N=0
\ \Longleftrightarrow
\operatorname{Res}_{s=0}\mathcal M(s)=0
\ \Longleftrightarrow
\sum_{n\ge n_0}\Lambda(n)n\,|J(1/n)|<\infty .
$$

If $\kappa\ne0$ the last sum diverges by comparison with $\sum\Lambda(n)/n$. Thus the residue is the precise analytic quantity to eliminate. The ordinary zeta pole computes the residue. Its vanishing remains open.

## 6. What the existing results do and do not transfer

The algebraic trace $T$ is discontinuous in the ordinary complex topology. For example $2^{1/n}\to1$ and $T(2^{1/n})=0$ for all sufficiently large $n$. The denominator proof applies with $w=2$, $c=0$ and $U=2^a$, and does not require the logarithm to belong to $K$. In particular no boundedness assertion for $T$ on arbitrary convergent sequences can prove (A).

The missing information in this example is exactly whether $\log 2\in K$. Ruling that out would itself give algebraic independence of $\pi,e^\pi,\log2$. A proof of (A) must make real use of **both** $v\in K$ and $w=e^v\in K$.

An equivalent numerical formulation uses a mean square. For $z_p=e^{v/p}$ take the following average over embeddings of $M(w,z_p)$ fixing $M(w)$.

$$
E_p=\frac{1}{[M(w,z_p):M(w)]}\sum_\sigma|1-\sigma(z_p)|^2.
$$

For $p>N_*$ this is $|1-z_p|^2$ in the permitted case and $1+|z_p|^2$ in the other, since the nontrivial orbit is the full regular $p$-gon. Along primes, $E_p$ tends to 0 or 2. Thus the strict bound $\liminf_p E_p<2$ for all actual pairs would suffice. The distinguished complex branch alone tends to 1 in both cases.

## 7. A deformation on which the analogue holds exactly

We use regular exponential systems and a diagonal choice of digits to construct computable deformations on both sides of $\pi$. The construction also identifies the obstruction to passing to the limit.

Let $E$ be the set of all coordinates of nonsingular solutions of square systems $P_i(x,e^x)=0$ with rational polynomial $P_i$. The Jacobian is that of the composite in $x$. Each such solution is isolated by the inverse function theorem. Second countability and the countably many rational systems imply that $E$ is countable. It is an algebraically closed field, closed under exponentiation. To see the closure properties, put finitely many witnessing systems in separate diagonal blocks, then append equations for sums, products, reciprocals, exponential outputs or separable algebraic roots. The combined Jacobian is block triangular with invertible diagonal blocks. This also allows coefficients in $E$ in a new nonsingular system. We have $K\subset E$ since $i\pi$ is a simple root of $e^x+1=0$.

**Relative theorem.** For any algebraically closed $F_0\subseteq E$ and $x\notin E$,

$$
\boxed{
\mathcal D\big(\operatorname{acl}F_0(x,e^x)\big)
=\mathcal D(F_0)\oplus\mathbb Q x.
}
\tag{R}
$$

**Proof.** The two numbers $x,e^x$ are algebraically independent over $E$. Otherwise a nonzero polynomial relation $R(x,e^x)=0$ over $E$ gives an isolated zero of the nonzero entire function $R(t,e^t)$. Nontriviality follows from growth at positive real infinity. Differentiate to one less than the multiplicity to obtain a simple equation of the same type, contradicting $x\notin E$.

On $L=\operatorname{acl}E(x,e^x)$ use the derivation $\delta$ fixing $E$ with $\delta x=1$, $\delta e^x=e^x$. Its constants equal $E$ by Ax, since $L$ has transcendence degree two over $E$. Take $u,y=e^u\in L$. Represent both rationally using $x,e^x$ and a primitive element $\theta$ with separable equation $A(x,e^x,\theta)=0$. Write the rational representatives as $U,W$ and consider the three equations in $t,s,z$,

$$
A(t,e^t,s)=0,\qquad z-U(t,e^t,s)=0,\qquad
e^z-W(t,e^t,s)=0.
$$

After clearing denominators the Jacobian determinant at $(x,\theta,u)$ is, up to a nonzero factor, $A_s\,y\,(\delta y/y-\delta u)$. This follows by eliminating $s$ through the first row and then $z$ through the second. A nonzero determinant would force $x\in E$. Thus $\delta y/y=\delta u$. Ax on the pairs $(x,e^x),(u,y)$ now forces $\delta u\in\mathbb Q$, since otherwise three degrees would be necessary over the constants. It follows that $u=c+rx$ for $c\in E$, $r\in\mathbb Q$.

If both $u,y$ lie in $\operatorname{acl}F_0(x,e^x)$ then so do $c$ and $e^c=y/(e^x)^r$, with the appropriate root of unity allowed. The intersection of this algebraic closure with $E$ is $F_0$, since $x,e^x$ are independent over $E$. This proves (R), including its reverse by rational powers. $\square$

### Computable points on both sides of $\pi$

For clarity, $E$ can be enumerated as a sequence of computable numbers, allowing repetitions. Enumerate the rational systems and rational complex polydisks with rational approximate inverse matrices. For the system map $G$ test whether $z\mapsto z-A G(z)$ has derivative norm less than $1/2$ throughout the disk and moves the center by less than half the radius. Use the sup norm, an invertible $A$, and strict bounds by interval arithmetic with increasing precision. Dovetail the tests. Each certificate gives a computable unique simple root by contraction. Every simple root has such a disk by continuity and approximation of its inverse Jacobian. No equality test between computable complex numbers is needed.

Write this enumeration as $a_j$. Put $b_1=3$, $b_{j+1}=b_j!$. Construct

$$
X=\sum_{j\ge1}d_j10^{-b_j},\qquad d_j\in\{1,2\}.
$$

At step $j$ approximate $a_j$ to error below $10^{-b_j}/10$. Choose whichever of the two new rational prefixes is farther from this approximation, with ties resolved by choosing 1. The chosen prefix is at distance at least $0.4\cdot10^{-b_j}$ from $a_j$ and the remaining tail is below $0.01\cdot10^{-b_j}$. Thus $X$ is computable and outside $E$.

For $\epsilon_n=10^{-n}X$ and $T_n^\pm=P\pm\epsilon_n$, both $T_n^\pm$ lie outside $E$. By (R) with $F_0=k$ and Hermite–Lindemann,

$$
\boxed{\mathcal D(\operatorname{acl}\mathbb Q(T_n^\pm,e^{T_n^\pm}))
=\mathbb Q T_n^\pm.}
$$

This is the exact analogue for the deformed generators. The period direction $iP$ disappears from these two-generator fields. Applying (R) with $F_0=K$ and $x=\epsilon_n$ shows that adjoining the deformation to the original field retains **every** original obstruction. This rules out a proof by simple field enlargement.

## 8. A concrete separation estimate at the undeformed point

There is a way to state the missing estimate without presuming a numerical relation. Use the branches of Section 5 for arbitrary $v,w\in K$, $w\ne0$, and keep only those with $\kappa\ne0$. Set

$$
\Delta(t)=F(t)F(-t)-1
=\Delta(0)+F(0)^2\kappa t^2+O(t^4).
$$

For all sufficiently large $n$, $\Delta(\epsilon_n)$ lies outside $E$. Indeed $\Delta'(t)=2F(0)^2\kappa t+O(t^3)$ is nonzero for all sufficiently small nonzero $t$. If $\Delta(\epsilon_n)$ belonged to $E$, we could append $\Delta(t)=\Delta(\epsilon_n)$ to the implicit branch equations over $E$. Use auxiliary variables for the branches at $t,-t$, for their exponential inputs and for negatives as needed. Clear all denominators, which are nonzero at the point. The branch equations have invertible Jacobian in the auxiliary variables. After their elimination the last derivative is $\Delta'(\epsilon_n)\ne0$. Thus the whole system is nonsingular and would force $\epsilon_n\in E$, a contradiction.

The following stronger quantitative requirement is **open and equivalent to the original length-two target**.

$$
\boxed{
\limsup_{n\to\infty}
\frac{|\Delta(\epsilon_n)|}{|\kappa|\epsilon_n^2}>1
\quad\text{for every such pair of branches.}}
\tag{S}
$$

In fact the ratio tends to infinity if $\Delta(0)\ne0$ and to 1 if $\Delta(0)=0$. In the latter case $w=\pm e^v$, and changing the sign of $w$ leaves $C,\kappa$ unchanged. Section 5 then gives exactly an extra pair. Every extra pair conversely gives limit 1. Thus mere nonvanishing of every deformed value still allows the critical quadratic rate.

**Finite certificate per candidate.** Take a radius $\rho>0$ on which the branches are analytic up to and past the closed disk, and an upper bound $M_0>0$ for $|\Delta|$ there. If $\Delta(0)=0$, Cauchy's estimates give

$$
|\Delta(t)|\le |\kappa||t|^2+
\frac{4M_0}{3\rho^4}|t|^4\qquad (|t|\le\rho/2).
$$

Hence a single sample with

$$
0<\epsilon_n<\min\left(\rho/2,\rho^2\sqrt{3|\kappa|/(4M_0)}\right),
\qquad |\Delta(\epsilon_n)|>2|\kappa|\epsilon_n^2
$$

excludes the candidate. When $\Delta(0)\ne0$, some such sample always exists. The outstanding uniform step is to prove that every candidate with $\kappa\ne0$ has a passing sample.

### Why a fixed finite list of samples cannot suffice

For any prescribed nonempty finite set of positive real shifts $t_1,\ldots,t_s$, put $v=P^2$ and choose a positive rational $w$ with

$$
e^{P^2}<w<e^{P^2+\min_j t_j^2}.
$$

Then $V(t)=(P+t)^2$, $W(t)=w$, $\kappa=-2$ and

$$
\Delta(t)=w^2e^{-2(P^2+t^2)}-1.
$$

This candidate is false since $w>e^{P^2}$. Yet at every prescribed sample,

$$
0<|\Delta(t_j)|<1-e^{-2t_j^2}<2t_j^2=|\kappa|t_j^2.
$$

Thus no finite list chosen independently of the candidate guarantees a passing sample, even with fixed input $P^2$ and rational outputs. Any effective cutoff for this test has to use additional arithmetic information such as height. This does not preclude the bound in Section 2, which depends on the polynomial presentation and concerns a different test.

## Status

The trace dichotomy, finite degree and Gram alternatives, centered residue identity, relative deformation theorem and reduction to (S) are on-paper results. They use standard facts about traces, divisors and Weil height, together with the theorems of Ax, Baker and Nesterenko. The project-specific arguments have not been checked in Lean.

The [FDSP₂ generic specialization result](https://github.com/randogelist/attack-on-stokes/blob/35696c38b04b6d9f3c776cc426c796ffdcbce3ef/Irrationality-operator/FDSP2_CLASSICAL_SCHANUEL_MATCH/README.md) concerns generic points of its own branch family. No transfer from its germ independence to (A) or (S) has been established. Neither these results nor the KINGS degree bounds supply the missing estimate at $\pi$. The four original assertions, the length-two goal and full Schanuel remain open.

## References

- James Ax, “On Schanuel’s conjectures,” *Annals of Mathematics* 93 (1971), 252–268.
- Alan Baker, *Transcendental Number Theory*, Cambridge University Press, 1975, Theorem 2.1.
- Yu. V. Nesterenko, “Modular functions and transcendence questions,” *Sbornik Mathematics* 187 (1996), 1319–1348.
