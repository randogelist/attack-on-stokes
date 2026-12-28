# Factor two for critical powers with bounded upward variation

## Theorem

For a nonnegative finitely supported sequence on the positive integers let
$A=\sum_n x_n$, $E_3=\sum_n n^3 x_n^2$ and
$C=\sum_{a,b\ge1}(a+b)(a^2+ab+b^2)x_ax_bx_{a+b}$. Set

$$
 U_n=n^{5/3}x_n,\qquad P=\sum_{n\ge1}(U_n-U_{n+1})_+,\qquad
 M=\sum_{n\ge1}(U_{n+1}-U_n)_+ .
$$

Here $P$ counts total decreases, including the final drop to zero. There is no initial rise from zero in $M$. The notation is local to this note.

For every such sequence we have

$$
 \boxed{2AE_3-C\ \ge\ \frac{3}{20}P^3-18(3P^2M+M^3).} \tag{1}
$$

In particular, $C<2AE_3$ for every nonzero input with $400M\le P$. This includes every sequence with $n^{5/3}x_n$ nonincreasing, and allows some increases. There is no limit on the support size in this criterion. When $M=0$, the quantitative remainder is at least $3x_1^3/20$.

The proof below uses no real-number interval computation. Two polynomial sign checks are included as exact integer arithmetic in **polynomials.py**.

## 1. Cancellation on each fixed sum

For positive integers $a,b$ put $c=a+b$ and define

$$
 Q(a,b)=a^{-5/3}b^{-1/3},\quad
 K(a,b)=(a^2+ab+b^2)(ab)^{-5/3}c^{-2/3},\quad
 T=K-Q-Q^{\mathsf T}.
$$

With $t=a/c$ and $p=t(1-t)$, one has

$$
 -c^2 T(a,b)=f(t)=\frac{t^{4/3}+(1-t)^{4/3}-(1-p)}{p^{5/3}} .
$$

We claim that $f$ is symmetric, strictly concave and has integral zero on $(0,1)$. A primitive is

$$
 \frac32\left[
 \left(\frac{t}{1-t}\right)^{2/3}
 -\left(\frac{1-t}{t}\right)^{2/3}
 -(2t-1)p^{-2/3}\right].
$$

It tends to zero at both ends by expansion, and $f$ has integrable singularities of order $t^{-2/3}$ and $(1-t)^{-2/3}$. Differentiation gives

$$
 \begin{aligned}
 9p^{11/3}f''(t)={}&(1-t)^{4/3}\big(40(1-t)^2-10p+4t^2\big)\\
 &+t^{4/3}\big(40t^2-10p+4(1-t)^2\big)-40+140p-28p^2 .
 \end{aligned}
$$

By symmetry take $q=(t/(1-t))^{1/3}\ge1$ and write $d=1+q^3$,
$A_0=40-10q^3+4q^6+q^4(4-10q^3+40q^6)$ and
$B_0=40d^4-140q^3d^2+28q^6$. Multiplying the displayed expression by $d^4$ gives $A_0 d^{2/3}-B_0$. All 34 coefficients of $B_0^3-A_0^3d^2$ in $q-1$ are positive. Thus $f''<0$.

For an integer $c\ge2$ divide the unit interval into $c-1$ equal cells. The point $j/c$ lies between the midpoint of the $j$th cell and $1/2$, for $1\le j<c$. Symmetry, concavity and Jensen's inequality give

$$
 \frac1{c-1}\sum_{j=1}^{c-1}f(j/c)\ \ge\ \int_0^1 f(t)\,dt=0 .
$$

Consequently $\sum_{a+b=c}T(a,b)\le0$ on every complete sum. At $c=2$ the gain is $-T(1,1)=2-3/2^{2/3}>11/100$.

## 2. A one-sided bound on the error

For $a\le b$ the following estimate will control incomplete sums.

$$
 T(a,b)_+\ \le\ \frac13 a^{-2/3} b^{-4/3}\big(1-(a/b)^{1/3}\big). \tag{2}
$$

To see this put $s=(a/b)^{1/3}$. Dividing by $Q(a,b)$ reduces it to

$$
 \frac{1+s^3+s^6}{(1+s^3)^{2/3}}\le1+\frac13 s^3+\frac23 s^4 .
$$

After cubing, the difference
$(3+s^3+2s^4)^3(1+s^3)^2-27(1+s^3+s^6)^3$ is nonnegative. Substituting $s=1/(1+x)$ and multiplying by $(1+x)^{18}$ gives a polynomial with all 15 coefficients positive. This covers $0<s\le1$ and the endpoint $s=0$ follows directly.

## 3. The mixed terms of three prefixes

Let $X^{(k)}_n=n^{-5/3}{\bf1}_{n\le k}$. Let $\mathcal D$ be the symmetric trilinear form whose diagonal is $2AE_3-C$. We now prove

$$
 \frac3{20}\le D_{k,l,m}:=\mathcal D(X^{(k)},X^{(l)},X^{(m)})\le18
 \qquad(1\le k\le l\le m).
 \tag{3}
$$

Write $A_k=\sum_{a\le k}a^{-5/3}$ and $E_k=\sum_{b\le k}b^{-1/3}$. The three placements of the index $c=a+b$ give

$$
 3D_{k,l,m}
 =2(A_kE_l+A_lE_k+A_mE_k)
 -\left(\sum_{\substack{a\le k,b\le l\\ c\le m}}K+
         \sum_{\substack{a\le k\\ c\le l}} K+
         \sum_{c\le k} K\right).
$$

Call the three summation regions $R_1,R_2,R_3$. Define $W=Q+Q^{\mathsf T}$ and
$B_j=\sum_{a,b\le j,\,c>j} Q(a,b)$. Substitute $K=W+T$ and complete the first two regions to the same $k$ by $l$ rectangle. This gives the identity

$$
 \begin{aligned}
 3D_{k,l,m}={}&2(A_m-A_k)E_k+2B_k\\
 &+\sum_{a\le k,b\le l,c>m} W+
   \sum_{a\le k,b\le l,c>l} W
 -\sum_{i=1}^3\sum_{R_i}T .
 \end{aligned}
 \tag{4}
$$

### Lower bound

Each region contains all pairs with $c\le k$. Write $S_k=-\sum_{c\le k}T\ge0$. Only the first two regions include larger sums. Hence

$$
 3D_{k,l,m}\ge 3S_k+2B_k-2\sum_{a\le k,\,b\ge1,\,c>k} T(a,b)_+.
$$

For a fixed $a\le k$ put $t=(a/k)^{1/3}$ and $V_a=a^{-2/3}k^{-1/3}$. The $a$th row of $B_k$ has $a$ terms, so its contribution is at least $V_a$.

For $b>k$, use (2). Bound the sum of $b^{-4/3}$ above by the integral starting at $k$, and the subtracted sum of $b^{-5/3}$ below by the integral starting at $k+1$. Thus

$$
 \sum_{b>k} T(a,b)_+
 \le V_a\left(1-\tfrac12(k/(k+1))^{2/3}t\right)
 \le V_a(1-2^{-5/3}t).
$$

For the part $a,b\le k$, $c>k$, assign both orders to the smaller index, named $a$. There are at most $a$ choices of $b$, always with $b>k/2$. By (2) both orders combined cost at most

$$
 V_a\,\frac{2^{7/3}}3\,t^3(1-t)\ \le\
 V_a\,\frac{4\cdot 2^{7/3}}{81}\,t ,
$$

using $t^2(1-t)\le4/27$. Since $2^{-5/3}>0.31$ and $4\cdot2^{7/3}/81<0.25$, the saving is at least $0.06\,V_a t$ per row. The sum of $V_a t=a^{-1/3}k^{-2/3}$ is at least 1.

When $k\ge2$ we have $S_k>0.11$ from $c=2$. Therefore $D_{k,l,m}\ge0.11+2(0.06)/3=0.15$. When $k=1$ the only possible crossing pair inside the square is $(1,1)$, where $T_+=0$. The tail saving alone gives $D_{1,l,m}\ge 2(0.31)/3>0.15$.

This lower bound alone proves the monotone case by nonnegative linear combination. The next step extends it to profiles with upward variation.

### Upper bound

The tail integral and $E_k\le(3/2)k^{2/3}$ give $2(A_m-A_k)E_k\le9/2$. The sum of the last $a$ entries of the decreasing list $b^{-1/3}$, $1\le b\le j$, is at most $a E_j/j$. Thus

$$
 B_j\le\frac{E_j}{j}\sum_{a=1}^j a^{-2/3}\le\frac92 .
$$

Each of the two incomplete rectangle sums of $W$ in (4) is at most $2B_l$, so all three boundary terms together are at most 27.

For $0<t\le1/2$, (2) and its real-variable proof give $-f(t)\le t^{-2/3}/3$. Indeed $1-(t/(1-t))^{1/3}\le1-4t/3\le(1-t)^{4/3}$. Also $f(t)\le f(1/2)=8-6\sqrt[3]{2}<1/2$. The trapezoid inequality for a concave function on $[1/c,1-1/c]$ and zero total integral give

$$
 \sum_{j=1}^{c-1}f(j/c)
 \le c\int_{1/c}^{1-1/c} f(t)\,dt+f(1/c)
 \le 2c^{2/3}+\tfrac12 .
$$

This also holds for $c=2$. After division by $c^2$ and summation from 2 onwards we obtain $S_k\le 2\cdot 3+1/2=6.5$ by integral comparison. For $c>k$ the first two regions each have at most $k$ ordered pairs on that sum, giving at most $(k/2)\sum_{c>k} c^{-2}\le1/2$ apiece toward $-\sum T$. Consequently

$$
 3D_{k,l,m}\le 9/2+27+3(6.5)+1=52<54 .
$$

## 4. Combining the prefixes

The signed identity $x=\sum_k (U_k-U_{k+1})X^{(k)}$ is immediate by telescoping. Expand $\mathcal D(x,x,x)$. The terms with three positive coefficients contribute at least $(3/20)P^3$ by (3). Those with two negative coefficients are nonnegative. Those with one or three negative coefficients cost at most $18(3P^2M+M^3)$. This proves (1). When $400M\le P$ and $P>0$, the right side is strictly positive since $18(3/400+1/400^3)<3/20$.

The result also holds for sequences supported on multiples of an integer $d$, if the criterion is applied after compressing $x_{dn}$ to the index $n$. Both sides of the original inequality scale by $d^3$. For infinite nonincreasing $U$ with finite $A,E_3$, truncation preserves the hypothesis and the remainder $3x_1^3/20$.

The remaining difficulty is to handle the signed mixed terms for profiles with substantial increases. Formula (4) holds without any assumption on the input. The loss in (1) comes from bounding those terms separately by the same upper constant.

## 5. Why two other sufficient conditions miss even a single prefix

This observation is independent of the proof above. For $x=X^{(N)}$, estimate (3) gives $0<2AE_3-C\le18$ uniformly in $N$. The sufficient condition (2) of the [Fourier bound](../PROOF.md) fails for large $N$. Indeed the Fourier correction is at most $(\sum p)(\sum_{n\le N}1/n)^2$, the diagonal sum is bounded, and $AE_3\ge N^{2/3}$.

The [harmonic estimate](../Harmonic/HARMONIC.md) has a different limitation. In its notation set

$$
 \mathcal Q=\sum_{a,b}\left(\frac{2b}{a+2b}\right)^2 y_a y_b^2,
 \quad J=\sum_{a,b} y_a y_b y_{a+b},\quad y_n=nx_n.
$$

Before replacing $\mathcal Q$ by its lower bound $8J/(9\sqrt3)$, the expansion in its formula (3) is an identity. Thus the right side of that formula equals

$$
 2AE_3-C-\mathcal Q+\frac{8}{9\sqrt3}J.
$$

This tends to $-\infty$ on these prefixes. To see it, $y_n=n^{-2/3}$ up to $N$. Summing first over $c=a+b\le N$ gives

$$
 \frac{J}{\log N}\longrightarrow\int_0^1 [t(1-t)]^{-2/3}\,dt
 \le 6\cdot2^{-1/3}\left(1+\frac{2^{2/3}-1}{4}\right)<5.5.
$$

Use the chord upper bound for the convex factor $(1-t)^{-2/3}$ on $[0,1/2]$ and symmetry. Retaining only $c\le N$ in $\mathcal Q$ and putting $r=(1-t)/t$ yields

$$
 \liminf_{N\to\infty}\frac{\mathcal Q}{\log N}
 \ge \int_0^\infty \frac{4r^{2/3}}{(1+2r)^2}\,dr
 = 2^{1/3}\frac{4\pi}{3\sqrt3}>3.
$$

The integral follows by putting $u=2r$, integrating by parts, and using partial fractions after $u=z^3$. For both limits each shell is $1/c$ times an interior Riemann sum. Near the endpoints its integrand is bounded by a constant times $t^{-2/3}+(1-t)^{-2/3}$ or less singular powers. Integral comparison bounds the omitted endpoint portions uniformly by $O(\epsilon^{1/3})$ when their width is $\epsilon$. The convergence of the shell averages therefore passes to the logarithmically normalized harmonic sums.

Since $5.5\cdot 8/(9\sqrt3)<3$, the lost amount grows at least logarithmically, whereas the true deficit stays bounded. This rules out using that harmonic lower bound alone as a universal proof. It also makes retaining the cancellation at fixed $a+b$ a concrete target for further work.
