# Fixed reflected zeta derivatives recover every odd zeta value

**OZDI_FIXED_PAIR_RECOVERY** · B-Tier · 19 December 2026  
Paper proof. See [the B-Tier register](OZDI_FIXED_PAIR_RECOVERY_B-TIER.txt) for the precise Lean scope and evidence. No conjectural input or priority claim.

## 1. Numerical theorem

Fix one integer $k\ge1$ throughout. For any cutoffs $a\ge0,\ b\ge1$, let
$$
 E_{a,b}=\mathbb Q\big(
 \zeta^{(m)}(2k+1):m\ge a,\ 
 \zeta^{(\ell)}(-2k):\ell\ge b\big).
$$
All entries are ordinary complex numbers. No variable representing a moving argument enters this field.

**Theorem 1 (exact recovery).** For every such pair of cutoffs,
$$
\boxed{\begin{aligned}
 E_{a,b}&=E_{0,1}\\
 &=\mathbb Q\big(\pi^2,\ \gamma+\log(2\pi),\
      \zeta(2j+1)\ (j\ge1),\
      \zeta^{(m)}(2k+1)\ (m\ge0)\big).
\end{aligned}}                                                     \tag{1}
$$
In particular, at the single pair $3,-2$, the two derivative lists still recover every odd zeta value after **any finite deletion**. Each recovered number is a rational function with rational coefficients in a finite subset of what remains. The proof gives existence, without an effective upper bound for the orders needed for that rational expression.

**Theorem 2 (raw derivative rank).** For $N\ge0$ let $r_+$ be the dimension over $\overline{\mathbb Q}$ of the span of the orders $0,\ldots,2N$ at $2k+1$. Let $r_-$ be the corresponding dimension for orders $1,\ldots,2N+1$ at $-2k$. Then
$$
\boxed{\binom{r_++1}{2}+\binom{r_-+1}{2}\ \ge\ N+2.}                \tag{2}
$$
In particular,
$$
 \max(r_+,r_-)\ge\frac{\sqrt{4N+9}-1}{2},\qquad
 t_++t_-\ge\frac{\sqrt{8N+9}-3}{2},                               \tag{3}
$$
where $t_\pm$ count the orders whose individual raw derivatives are transcendental. At least one of the two fixed arguments has infinitely many transcendental derivatives. Which one may depend on $k$.

The inequality (2) also holds for dimensions over **any** subfield $K\subset\mathbb C$ over which $\pi$ is transcendental. Section 5 gives a finite algebraic recovery bound for incomplete data.

These statements concern one fixed numerical pair. A relation valid across a moving sequence of arguments is a different question.

## 2. Two identities at the fixed pair

Use the meromorphic functions
$$
 A(z)=\zeta(2k+1-z),\quad B(z)=\frac{\zeta(-2k+z)}z,\quad
 G=\frac{(-1)^k(2k)!}{2(2\pi)^{2k}},\quad
 L(z)=\prod_{j=1}^{2k}(1-z/j).
$$
The singularity of $B$ at zero is removable. The classical zeta functional equation and the gamma recurrence give
$$
 B(z)=G\,A(z)L(z)U(z),\qquad
 U(z)=(2\pi)^z\Gamma(1-z)\frac{\sin(\pi z/2)}{\pi z/2}.             \tag{4}
$$
The constant term is $B(0)=G A(0)\ne0$. Taking the product at $z$ and $-z$, use $\Gamma(1-z)\Gamma(1+z)=\pi z/\sin(\pi z)$. With
$$
 P(x)=\prod_{j=1}^{2k}(1-x/j^2),\qquad
 f(x)=\frac{\tan(\sqrt{x}/2)}{\sqrt{x}/2}\in\mathbb Q[[x]],
 \qquad \theta=\pi^2
$$
this gives
$$
 B(z)B(-z)=G^2 P(z^2) A(z)A(-z) f(\theta z^2).                    \tag{5}
$$
The even meromorphic function defining $f$ does not depend on the choice of square root. In particular $f(0)=1$.

The formal logarithm in (4), after division by the constant term, yields
$$
 \log U(z)=(\gamma+\log(2\pi))z+
  \sum_{r\ge2}\big(1-\mathbf1_{2\mid r}2^{1-r}\big)
                         \frac{\zeta(r)}{r}z^r.                    \tag{6}
$$
Indeed the expansion of $\log\Gamma(1-z)$ contributes $\gamma z+\sum_{r\ge2}\zeta(r)z^r/r$ and Euler's sine product supplies $-\sum_{j\ge1}\zeta(2j)z^{2j}/(j\,2^{2j})$.

The constant $G=B(0)/A(0)$ belongs to $E_{0,1}$. All coefficients of $U$ therefore belong to it by (4). The coefficient of $z^2$ in (6) is $\pi^2/24$. Its linear and odd coefficients recover the other constants in (1). Conversely each even zeta value is a rational multiple of the corresponding power of $\pi$, and $G$ is rational in $\theta$. Exponentiating (6) and using (4) gives the second equality in (1).

## 3. Why finite deletions change no field

Let $E=E_{a,b}$ and let $\sigma$ be any field automorphism of $\mathbb C$ fixing $E$ pointwise. Acting on Taylor coefficients can change $A$ and $B$ only by polynomials $U_0,V_0\in\mathbb C[z]$, respectively. Set $\lambda=\sigma(\pi)\ne0$. Applying $\sigma$ to each **finite coefficient identity** in (5) gives
$$
\begin{aligned}
 &(B(z)+V_0(z))(B(-z)+V_0(-z))\\
 &\quad=\sigma(G)^2 P(z^2)
 (A(z)+U_0(z))(A(-z)+U_0(-z))\,
 \frac{\tan(\lambda z/2)}{\lambda z/2}.                            \tag{7}
\end{aligned}
$$
The step uses only the rational Taylor coefficients of $f$. Both sides of the resulting formal identity are now germs of specified meromorphic functions on the whole plane, so (7) holds meromorphically. No continuity of $\sigma$ or action on an infinite analytic sum is assumed.

Evaluate at $z=2m$ for large positive integers $m$. The left side grows at most polynomially since
$$
 B(-2m)=0,\qquad B(2m)=\frac{\zeta(2m-2k)}{2m}\sim\frac1{2m}.
$$
With $v=m-k$ the functional equation gives
$$
 |A(2m)|=|\zeta(1-2v)|=\frac{2(2v-1)!}{(2\pi)^{2v}}\zeta(2v).
$$
This dominates every fixed exponential in $m$, also after adding $U_0(2m)$. The other factor $|A(-2m)+U_0(-2m)|$ is bounded below by a positive constant eventually unless $U_0\equiv-1$. In that case it is at least $2^{-(2k+1+2m)}$ by the term at two in the Dirichlet series. Thus the product of the two factors still dominates every exponential. Also $P(4m^2)\ne0$ eventually. A tangent pole at any of these large points is impossible by (7).

It follows that $\tan(m\lambda)\to0$. Consequently
$$
 e^{2im\lambda}=\frac{1+i\tan(m\lambda)}{1-i\tan(m\lambda)}\to1.
$$
Consecutive quotients give $e^{2i\lambda}=1$, so $\sigma(\pi)=l\pi$ for some nonzero integer $l$. The same argument for $\sigma^{-1}$ gives an integer inverse to $l$. Thus $l=\pm1$ and $\sigma$ fixes $\theta$ and $G$.

Now the right side of (7) vanishes at all large $2m$. Since $B(2m)+V_0(2m)\ne0$ eventually, $V_0(-2m)=0$ for all such $m$, forcing $V_0=0$. Cancel the common meromorphic factors between (5) and (7). This leaves
$$
 U_0(-z)A(z)=-U_0(z)\big(A(-z)+U_0(-z)\big).
$$
At $z=2m$ the right side grows at most polynomially. The factorial growth of $A(2m)$ forces $U_0=0$.

Every coefficient of both lists is therefore fixed by every automorphism of $\mathbb C$ over $E$. The fixed field is exactly $E$. For an element algebraic over $E$ but outside it, use a distinct conjugate by separability and extend the embedding to an automorphism by choosing a transcendence basis and passing to algebraic closures. For a transcendental element include it in a transcendence basis over $E$, translate it by one while fixing the remaining basis, and extend. This proves the first equality of (1). Arbitrary finite deletions leave a field containing such a pair of tails, so the same conclusion follows.

**Consequence for independence.** In any pair of tails delete a further $d$ entries. Each deleted entry is a rational expression in finitely many of the remaining entries. The union of these finitely many supports and the deleted entries has transcendence deficiency at least $d$ when counted by labels. Thus the combined raw numerical tails have unbounded deficiency. This does not decide the independence of the positive odd zeta values alone.

## 4. A quantitative rank proof

**A support lemma.** Over a characteristic-zero field let $c,d$ be polynomials of degree at most $m$ with $c(0)=d(0)\ne0$ and
$$
 d(x)=c(x) f(x)\pmod{x^{m+1}}.
$$
Then the total number of nonzero coefficients of $c,d$ is at least $m+2$.

To prove this, substitute $x=-4y^2$. The coefficients through degree $2m+1$ of
$$
 y\,d(-4y^2)\cosh y-c(-4y^2)\sinh y
$$
vanish. Multiply the coefficient of $y^{2j+1}$ by $(2j+1)!$ for $0\le j\le m$. These equations give a linear combination of the columns $\binom{2j+1}{e}$ with $e=2i$ for each nonzero $c_i$ and $e=2i+1$ for each nonzero $d_i$. The multipliers are respectively $-(-4)^i e!c_i$ and $(-4)^i e!d_i$.

For increasing nonnegative row indices $r_i$ and column indices $e_i$ the square matrix $\binom{r_i}{e_j}$ has strictly positive determinant over the integers if $e_i\le r_i$ for all $i$. Indeed it counts disjoint directed path families from $(-r_i,0)$ to $(0,e_i)$ with east and northeast steps. In the determinant expansion intersecting families cancel by exchanging path tails at a first intersection. Only the ordered matching can be disjoint, and taking all northeast steps first gives such a family. Positivity over the integers gives nonvanishing in characteristic zero.

Order the active columns $e_1<\cdots<e_l$. If $l\le m+1$ and $e_i\le 2i-1$ for each $i$, the first $l$ rows give an invertible matrix. Otherwise, at the first violating $i$ we have $i\ge2$ because $e_1=0$. All columns from $i$ onward vanish on the first $i-1$ rows and the earlier square minor is invertible. Both cases contradict the nonzero multipliers. This proves the lemma.

**Rank transfer.** Put $x=z^2$ and normalize
$$
 C(x)=P(x)\frac{A(z)A(-z)}{A(0)^2},\qquad
 D(x)=\frac{B(z)B(-z)}{B(0)^2}.
$$
By (5), $D=C f(\theta x)$ and $C_0=D_0=1$. Suppose $\theta$ is transcendental over $K$. On the finite $K(\theta)$-vector space spanned by $C_i,D_i$ for $0\le i\le N$, take a $K(\theta)$-linear map to $K(\theta)$ fixing 1, using a basis starting with 1. Denote the images by $\widetilde C_i,\widetilde D_i$. The recurrence is preserved because all its multipliers belong to $K(\theta)$. Set
$$
 c_i=\theta^{-i}\widetilde C_i,\qquad d_i=\theta^{-i}\widetilde D_i.
$$
Then $d=c f$ through degree $N$. Regard each entry as a rational function of the indeterminate $\theta$. Let $w$ be numerator degree minus denominator degree, with $w(0)=-\infty$. Since $f$ and $1/f$ have rational coefficients, for each $j$
$$
 M_j=\max_{i\le j} w(c_i)=\max_{i\le j}w(d_i).
$$
Partition $0,\ldots,N$ into maximal intervals $[p,q]$ where $M_i$ is constant, say $M$. Earlier indices have smaller degree. On this interval take the coefficient of $\theta^M$ in the Laurent expansion at infinity of each $c_i,d_i$. The resulting lists, shifted to start at zero, obey the support lemma with $m=q-p$. Indeed both leading coefficients at $p$ are equal and nonzero and the earlier indices contribute zero. The interval therefore contains at least $q-p+2$ occurrences of $w(c_i)=M_i$ or $w(d_i)=M_i$, counting the two lists separately.

Within the first list, the selected $\widetilde C_i$ have strictly increasing degrees $i+M_i$. They are linearly independent over $K$, so the original selected $C_i$ are independent as well. The same holds for $D_i$. Summing gives
$$
 \dim_K\langle C_0,\ldots,C_N\rangle+
 \dim_K\langle D_0,\ldots,D_N\rangle\ge N+1+\#\{\text{intervals}\}\ge N+2. \tag{8}
$$
Every $C_i$ belongs to the span of pairwise products of coefficients of $A$ through $2N$, scaled by the same nonzero $A(0)^{-2}$. The factor $P$ has rational coefficients. The analogous assertion for $D_i$ uses $B$. Each Taylor coefficient differs from its raw derivative by a nonzero rational factor. Products in a space of dimension $r$ span a space of dimension at most $r(r+1)/2$. This proves (2), using the transcendence of $\pi$ for $K=\overline{\mathbb Q}$.

For the total count in (3), $r_\pm\le1+t_\pm$. With $t=t_++t_-$ the sum in (2) is at most $(t^2+3t+4)/2$. Solving the quadratic gives the claimed lower bound. If either rank stays bounded, the other is at least $(\sqrt2-o(1))\sqrt N$.

## 5. A finite recovery bound and the logarithmic derivatives

**Finite data.** Let $K$ be any subfield of $\mathbb C$. If the two lists through $2N$ and $2N+1$ have ranks over $K$ satisfying
$$
 \binom{r_++1}{2}+\binom{r_-+1}{2}\le N+1,
$$
then
$$
 \boxed{[K(\pi^2):K]\le N(N+1)/2.}                                  \tag{9}
$$
For instance, take $K$ generated over $\mathbb Q$ by all entries in the lists except $m$ arbitrarily chosen ones. The inequality holds whenever $N\ge\binom{m+2}{2}$ since each side has rank at most one plus its number of missing entries. The resulting finite conclusion is algebraic recovery. Equation (1) gives rational recovery from the full tails.

For the proof write the vector $(C_i)_{i=0}^N$ as a linear combination of at most $\binom{r_++1}{2}$ columns over $K$ with scalar multipliers in $\mathbb C$, by expanding in a basis of its coefficient span. Do the same for $D$. Regard the multipliers as unknowns. Impose $D=C f(T x)$ through degree $N$ and $C_0=1$. This is a linear system over $K[T]$ with row degrees bounded by $0,1,\ldots,N$ and an extra constant row. Over $K(T)$ it is inconsistent by (8) applied to the indeterminate $T$, since the two column counts sum to at most $N+1$. At $T=\pi^2$ it is consistent. The generic rank of the augmented matrix therefore drops at this specialization, since the rank of the coefficient matrix cannot increase. A nonzero generic maximal minor of the augmented matrix vanishes at $\pi^2$ and has degree at most $\sum_{i=0}^N i$, as required.

**Logarithmic derivatives.** Define
$$
 L_r^-=r![z^r]\log(B(z)/B(0)),\quad
 L_r^+=r![z^r]\log(A(z)/A(0)),\quad
 H_{2k}^{(r)}=\sum_{j=1}^{2k}j^{-r}.
$$
By (4) and (6), for $r\ge2$,
$$
 \frac{L_r^--L_r^+}{(r-1)!}+H_{2k}^{(r)}
 =\big(1-\mathbf1_{2\mid r}2^{1-r}\big)\zeta(r).                    \tag{10}
$$
For even orders $r=2,\ldots,2N$ the differences are linearly independent modulo $\overline{\mathbb Q}$ over $\overline{\mathbb Q}$, since the right sides are nonzero rational multiples of distinct positive powers of $\pi^2$. At each even order at least one of the two logarithmic derivatives is transcendental. At least one fixed side has upper density at least $1/2$ among even orders. This last assertion concerns logarithmic derivatives. The raw derivative result is (2)–(3).

For odd $r\ge3$ equation (10) is exact recovery of $\zeta(r)$. The rational rank of $1$ and the odd differences up to $r\le L$ equals the rank of $1$ and the corresponding odd zeta values. In particular the classical Ball–Rivoal lower bound transfers directly. No assumption of algebraic independence is needed.

## 6. All integer reflection pairs

Together with the reflected odd case above, these two variants cover all integer pairs $q,1-q$ for $q\ge1$.

**Positive even $q\ge2$.** Take $A(z)=\zeta(q-z)$, $B(z)=\zeta(1-q+z)$ and $L(z)=\prod_{j=1}^{q-1}(1-z/j)$. Then (4) holds with
$$
 G=\frac{2(-1)^{q/2}(q-1)!}{(2\pi)^q},\qquad
 U(z)=(2\pi)^z\Gamma(1-z)\cos(\pi z/2).
$$
The product of the two unit factors is $1/f(\theta z^2)$, so the normalized roles of $C,D$ in (8) interchange with $P(x)=\prod_{j<q,\ j\ge1}(1-x/j^2)$. The rank bounds use raw orders $0,\ldots,2N$ on both sides. The odd logarithmic coefficients are unchanged and $[z^2]\log U=-\pi^2/24$. Higher even coefficients are rational in $\pi^2$.

For the finite deletion argument use $z=2m+1$. Then $B(-z)=0$, $B(z)\to1$, and $A(z)$ grows factorially along negative odd arguments. If $U_0=-1$, the Dirichlet term at two still bounds $A(-z)-1$ from below. Equation (7) now has factor $(\lambda z/2)\cot(\lambda z/2)$ and forces $\cot((2m+1)\lambda/2)\to0$. Hence $e^{i(2m+1)\lambda}\to-1$ and consecutive quotients again give $\lambda\in\pi\mathbb Z$. The inverse automorphism yields $\lambda=\pm\pi$. For $V_0=-1$, $B(z)-1>0$ at the large test points, and in all other cases $B(z)+V_0(z)$ is eventually nonzero as well. This gives $V_0=U_0=0$ as before. Thus (1) holds with positive and reflected derivatives replaced by those at $q,1-q$, including order zero in both full lists.

**The pole and zero pair.** Take $A(z)=-z\zeta(1-z)=1-\sum_{j\ge0}\gamma_j z^{j+1}/j!$ in the usual Stieltjes convention and $B(z)=\zeta(z)$. Here $G=-1/2$, $L=1$ and $U$ is the original unit in (4). The rank bound uses the list $1,\gamma_0,\ldots,\gamma_{2N-1}$ and orders $0,\ldots,2N$ at zero. At $z=2m$ the functional equation still gives superexponential growth for $A(z)$ and $B(-z)=0$. If $U_0(z)=z$, the remainder $A(-2m)-2m$ is at least $2m\,2^{-(1+2m)}$. Otherwise the uncancelled polynomial dominates the exponentially small correction to $A(-2m)$. As in the preceding case $B(2m)-1>0$. These checks give the same deletion argument. Every pair of tails of the Stieltjes constants and the derivatives at zero generates
$$
 \mathbb Q\big(\gamma_j\ (j\ge0),\ \pi^2,\ \log(2\pi),\
                  \zeta(2j+1)\ (j\ge1)\big).
$$
Here $\gamma_0=\gamma$ separates the two terms in the linear coefficient of (6).

## 7. Scope

The argument uses the classical functional equation, the Euler expansions for the gamma and sine functions, transcendence of $\pi$, and the elementary field and determinant arguments above. The first slope in (4) matches the [SHAKATOL identity](https://github.com/randogelist/attack-on-stokes/blob/cbaac7b86c21a2a12614c5df6b3e1b8cc78b33c4/shakatol/Shakatol.lean#L23). The source and native evidence for each formalization step are tracked separately in the register.

Field containment only tells us where the odd values can be expressed. It does not imply their algebraic independence, the transcendence of any prescribed odd value, or a choice of which fixed argument has infinitely many transcendental raw derivatives. Linear rank over the algebraic numbers and transcendence degree are different invariants.

## 8. Proof used by the Lean source

The native target is Theorem 1 for every integer $k\ge1$ and every ordered pair of natural cutoffs. The two auxiliary statements in this section make the same proof work with finite Taylor coefficient operations. They also give a route to the full field identity without assuming the coefficient table (6).

### 8.1. Conjugation before division

Put $D(z)=\zeta(-2k+z)$ and $t=\pi z/2$. Here $D$ denotes the raw reflected function. This notation is local to this subsection. The gamma recurrence gives a polynomial $P_0$ with nonzero constant term such that
$$
 D(z)=P_0(z)(2\pi)^z\Gamma(1-z)\sin(t)A(z),\qquad
 P_0(z)=\frac{2(-1)^k}{(2\pi)^{2k+1}}\prod_{j=1}^{2k}(j-z).
$$
Multiplying the two formulas at $z$ and $-z$ and using
$\Gamma(1-z)\Gamma(1+z)\sin^2(t)\cos(t)=t\sin(t)$ gives the analytic identity
$$
 t D(z)D(-z)\cos(t)
 = Q(z)z(-z)A(z)A(-z)\sin(t),\qquad
 Q(z)=(\pi/2)^2P_0(z)P_0(-z).
$$
Both sides are regular at the origin. If $U,V$ change the Taylor series of $A,B$ as in section 3, then the perturbation of $D$ is $zV(z)$. Leibniz's formula transports each finite derivative identity through the automorphism. The derivatives of sine and cosine at zero are rational. The new analytic germs therefore agree at every order, so they agree on a neighborhood by uniqueness of the analytic expansion. Cancel $z(-z)$ on the punctured neighborhood. The two resulting expressions are holomorphic off $0,\pm2k,\pm(2k+1)$. Their equality extends throughout the complement, which is connected.

### 8.2. Two integer sequences of samples

At even $z=2m$, write the transported identity as
$L_m\cos(m\lambda)=R_m\sin(m\lambda)$ with $\lambda=\sigma(\pi)$. The factorial and inverse estimates of section 3 imply $R_m\ne0$ eventually and $L_m/R_m\to0$. Indeed the inverse of $A(-2m)+U(-2m)$ has magnitude $O(4^m)$, and for every polynomial $W$ the quantity $4^mW(2m)/A(2m)$ tends to zero. Since sine and cosine cannot vanish together, cosine is nonzero for all large samples. Write $t_m=\tan(m\lambda)$. Then
$$
 (\cos\lambda-t_m\sin\lambda)t_{m+1}=t_m\cos\lambda+\sin\lambda .
$$
Taking limits gives $\sin\lambda=0$. Applying this to the inverse automorphism as well yields $\lambda=\pm\pi$. Now the even samples give $V=0$ as in section 3.

**CORRECTION:** At odd $z=2m+1$ the same cleared identity gives a shorter proof of $U=0$. Here the cosine vanishes, the sine is nonzero and $A(z)=0$ for large $m$. Consequently
$$
 (\sigma Q)(z)U(z)\big(A(-z)+U(-z)\big)=0 .
$$
If $U\ne0$, the first two factors are eventually nonzero. The third would force $U(-z)\to-1$, hence $U=-1$. But $A(-z)>1$ by the term at two in the Dirichlet series. This proves polynomial rigidity without cancelling at a trigonometric zero. The same automorphism argument recovers $\pi^2$ even when $k>1$.

### 8.3. Computing the remaining constants from Euler's product

For $|z|<1/2$ define
$$
 W(z)=(\gamma+\log(2\pi))z+
 \sum_{j=1}^\infty\left(-\log(1-z/j)-z/j\right).
$$
The series of absolute values after expanding the logarithm is bounded by
$\sum_{n\ge2}|z|^n\sum_{j\ge1}j^{-2}$. Interchange the sums to obtain
$$
 W(z)=(\gamma+\log(2\pi))z+\sum_{n\ge2}\zeta(n)z^n/n.
$$
Exponentiating the first $N$ summands after the linear term yields
$$
 \frac{N!}{\prod_{j=1}^{N}(j-z)}e^{-H_N z}
 = \Gamma_N(1-z)\left(1+\frac{1-z}{N}\right)e^{-(H_N-\log N)z},
 \qquad \Gamma_N(s)=\frac{N^s N!}{\prod_{j=0}^N(s+j)} .
$$
The Euler limit for gamma and the harmonic limit give $e^{W(z)}=(2\pi)^z\Gamma(1-z)$.

Say an automorphism fixes the derivatives of a germ if it fixes each derivative value at zero. Fixing the derivatives of a product and of one nonzero analytic factor implies fixing those of the other factor. To see this, let $m$ be the first nonzero derivative order of the fixed factor. In the Leibniz sum at order $n+m$, terms involving unknown orders above $n$ vanish. The multiplier at order $n$ is the nonzero fixed $\binom{n+m}n$ times the derivative of order $m$. Induction determines the remaining term. Also $e^W$ and $W$ have the same stabilizer because $W(0)=0$ and $(e^W)'=W'e^W$.

When $\sigma$ fixes $\pi^2$, it fixes the derivatives of $P_0(z)\sin(t)$, since both sign changes cancel. If it also fixes the positive derivative list, apply the preceding cancellation to
$$
 D(z)=e^{W(z)}\big(P_0(z)\sin(t)A(z)\big).
$$
The factor in parentheses is nonzero as an analytic germ, for instance by the nonzero reflected slope. Thus fixing the negative derivatives is equivalent to fixing the coefficients of $W$. Every positive even zeta value is already fixed by Euler's formula. The remaining coefficients give exactly $\gamma+\log(2\pi)$ and all odd zeta values. Taking fixed fields proves the second equality in (1). This derivation uses no assumption about the values of any transcendence degree.
