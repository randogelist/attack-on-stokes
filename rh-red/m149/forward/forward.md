# Dirichlet GRH implies every prime-product comparison

Assume GRH for primitive Dirichlet characters, including the conductor-one zeta function. For integers $q\ge2$ and $t\ge0$, let
$$
U_q(t)=\prod_{\substack{1\le j\le t\\qj+1\ \mathrm{prime}}}(qj+1)^{t-j}.
$$
Then $U_q(2n^2)\le U_q(n(n+q))^4$ for every integer $n\ge0$. This proof works for both parities. It combines an analytic argument with the finite integer check in [finite.js](finite.js).

For $0\le n\le q$ the assertion follows from monotonicity and $U_q(t)\ge1$. Suppose $n>q$, and set
$$
x=qn(n+q)+1,\quad y=2qn^2+1,\quad \lambda=y/x\in(1,2),\quad d=\varphi(q),\quad \delta=1/d.
$$
Write $P(z)=\sum_{p\equiv1\bmod q}(z-p)_+\log p$ over primes. Then $P(qt+1)=q\log U_q(t)$. We prove $4P(x)-P(y)>0$.

## 1. Average the primitive inducers

Use angle brackets for the average over the $d$ characters modulo $q$. Write $\chi^*$ for the primitive inducer of conductor $f_\chi$ and parity $a_\chi\in\{0,1\}$. Define
$$
F(s)=\left\langle -\frac{L'}{L}(s,\chi^*)\right\rangle
=\sum_{p,k\ge1} w(p^k)(\log p)p^{-ks},\qquad
w(p^k)=\langle\chi^*(p^k)\rangle
$$
for $\Re s>1$, with $p$ prime. When $p\nmid q$, orthogonality makes $w(p^k)$ the indicator of $p^k\equiv1\bmod q$. When $p^e\Vert q$, write $q=p^e m$. Only characters trivial on the $p^e$ component contribute, and they correspond to all characters modulo $m$. Orthogonality gives
$$
w(p^k)=\frac{\varphi(m)}d\,{\bf1}_{p^k\equiv1\bmod m}.
$$
In particular all weights lie in $[0,1]$ and $F(2)\ge0$.

Let $\alpha$ be the even proportion and $\beta=1-\alpha$. For $q>2$ both are $1/2$, and for $q=2$ only the principal character occurs. Set $c=\langle\log(f_\chi/\pi)\rangle$ and $\psi=\Gamma'/\Gamma$.

## 2. A weighted count of zeros

Use the classical completed Dirichlet functional equations and Hadamard products, as in [Helfgott, Part I, §§3.5.5 and 3.7.4, especially (3.97)–(3.98)](https://webusers.imj-prg.fr/~harald.helfgott/anglais/PartI.pdf#page=58). Complete each $L$ with $(f_\chi/\pi)^{(s+a_\chi)/2}\Gamma((s+a_\chi)/2)$ and include $s(s-1)$ for zeta. The product of these entire functions has order at most one, with zeros $\rho=1/2+i\gamma$ by GRH, counted with multiplicity. Write $\sum_\rho^*$ for the sum over all these zeros divided by $d$.

The functional equations pair the factors for conjugate characters. The logarithmic derivative of the product is odd about $1/2$. In its Hadamard product centered at $1/2$ the paired factors for $\pm\gamma$ cancel their exponentials, and oddness removes the constant in the logarithmic derivative. Include each central zero as a term $1/(s-1/2)$. Thus the normalized logarithmic derivative is
$$
G(s)=\sum_\rho^*\frac1{s-\rho}
=\delta\left(\frac1s+\frac1{s-1}\right)+\frac c2+
 \frac{\alpha\psi(s/2)+\beta\psi((s+1)/2)}2-F(s).
\tag{1}
$$
The sum is paired by opposite heights and converges locally uniformly off the poles since $\sum_\rho^*(1+\gamma^2)^{-1}<\infty$.

At $s=2$ this gives
$$
Z:=\sum_\rho^*\frac3{9/4+\gamma^2}=2G(2)
=3\delta+c+\alpha\psi(1)+\beta\psi(3/2)-2F(2)
\le
\begin{cases}
1.28 & q=2,\\
\log q-1.4+3/d & q\ge3 .
\end{cases}
\tag{2}
$$
Indeed $\psi(1)=-\gamma_E$, $\psi(3/2)=2-\gamma_E-2\log2$, $f_\chi\le q$, and for $q=2$ the conductor equals one.

## 3. Exact first integral

Put $S(z)=\sum_{p,k\ge1}w(p^k)(z-p^k)_+\log p$. For $z>1$,
$$
\begin{aligned}
S(z)&=\frac{\delta z^2}2-\sum_\rho^*\frac{z^{\rho+1}}{\rho(\rho+1)}+R(z),\\
R(z)&=z[(\delta-\alpha)(\log z-1)+B_0]
+\beta(\log z+1)-B_{-1}
-\sum_{j\ge2}\frac{b_j z^{1-j}}{j(j-1)},
\end{aligned}
\tag{3}
$$
where $b_j=\alpha$ for even $j$ and $\beta$ for odd $j$. The constants are the finite parts of $F$ at $0,-1$. Expanding (1) gives
$$
\begin{aligned}
B_0&=-\delta+c/2-\gamma_E/2-\beta\log2+
\frac12\sum_\rho^*\frac1{1/4+\gamma^2}\ge-2.3,\\
B_{-1}&=-3\delta/2+c/2-\gamma_E/2+\alpha(1-\log2)+Z/2\le\log q .
\end{aligned}
$$
These bounds follow from $-\log\pi\le c\le \log q-\log\pi$, $\beta\le1/2$ and (2).

To justify (3) without contour error terms, take the transform $\int_1^\infty S(z)z^{-s-2}\,dz=F(s)/(s(s+1))$ for $\Re s>1$. Substitute (1), using
$$
\frac12\psi((s+a)/2)=-\frac{\gamma_E}2+
\sum_{r\ge0}\left(\frac1{2(r+1)}-\frac1{s+a+2r}\right).
$$
Truncate the paired zero sum and the digamma sums, divide by $s(s+1)$ and take ordinary partial fractions. There is no polynomial part. The simple poles at $1,\rho,-j$ for $j\ge2$ give the terms in (3) with the corresponding exponents. At $0$ the two polar terms are $(\delta-\alpha)/s^2+(B_0-\delta+\alpha)/s$, and at $-1$ they are $\beta/(s+1)^2+(\beta-B_{-1})/(s+1)$, with the finite parts taken for the truncations. The coefficients converge by local uniform convergence after removing the poles. The other fractions converge absolutely, and the zero terms in (3) are bounded in absolute sum by a constant times $z^{3/2}$. Since $1/(s-u)$ and $1/(s-u)^2$ are the respective transforms of $z^{u+1}$ and $z^{u+1}\log z$, termwise transformation followed by uniqueness of the Laplace transform in $\log z$ proves (3). Both sides are continuous.

## 4. Bound the combined error

For $1\le\lambda\le2$ and real $\gamma$,
$$
\frac{|4-\lambda^{3/2+i\gamma}|}
{\sqrt{(1/4+\gamma^2)(9/4+\gamma^2)}}
\le\frac9{9/4+\gamma^2}.
\tag{4}
$$
In fact, for $u=\gamma^2\le5/2$ the squared numerator is at most $(4-\lambda^{3/2})^2+4\lambda^{3/2}u(\log\lambda)^2\le9+6u$, using $1-\cos t\le t^2/2$. Multiply by $9/4+u$ to get at most $81(1/4+u)$. For $u\ge5/2$ use $(4+\sqrt8)^2(9/4+u)/(1/4+u)\le (4+\sqrt8)^2(19/11)<81$. This bounds the combined zero contribution to $4S(x)-S(y)$ by $3Z x^{3/2}$ in absolute value.

Since $0\le\alpha-\delta\le1/2$ and $1<\lambda<2$, (3) yields
$$
4R(x)-R(y)\ge -(4-\lambda)x\left(\tfrac12\log x+2.3\right)-3\log q-4/x.
$$
Here the extra term $(\alpha-\delta)y\log\lambda$ is nonnegative, the $\beta$ terms combine nonnegatively, and the negative tail at $x$ is bounded using $\sum_{j\ge2}1/(j(j-1))=1$.

The weight $4(x-v)_+-(y-v)_+$ is nonpositive when $v\ge x$ and at most $(4-\lambda)x$ everywhere for $v\ge0$. Hence removing extra primes and powers from $4S(x)-S(y)$ costs at most
$$
(4-\lambda)x\left(\log q+\sum_{k\ge2}\theta(x^{1/k})\right),
\qquad \theta(t)=\sum_{p\le t}\log p .
$$
Here $\log q$ bounds the contribution from primes dividing $q$.

The elementary bound $\theta(t)\le t\log4$ follows by induction. At $2r$ the primes in $(r,2r]$ divide $\binom{2r}r\le4^r$, and at $2r+1$ those in $(r+1,2r+1]$ divide $\binom{2r+1}r\le4^r$ since the two middle binomial coefficients are equal. Thus for $x\ge10^6$,
$$
\frac1{\sqrt x}\sum_{k\ge2}\theta(x^{1/k})
\le(\log4)\left(1+x^{-1/6}+x^{-1/4}+x^{-3/10}
+(\log_2 x-5)x^{-1/3}\right)<1.81 .
$$
Each nonconstant summand decreases there, and at $10^6$ the last one is less than $0.15$.

Since $q^3<x$, the remaining terms after division by $x^{3/2}$ are bounded by
$$
\frac{3((5/6)\log x+2.3)}{\sqrt x}+\frac{\log x+4/x}{x^{3/2}}<0.05
\quad(x\ge10^6).
$$
We conclude that
$$
\frac{4P(x)-P(y)}{x^{3/2}}
\ge M-3Z-1.81(4-\lambda)-0.05,\qquad
M=\frac{4x^2-y^2}{2d x^{3/2}} .
\tag{5}
$$

## 5. Positive margin for the whole large range

Let $h=q/n\in(0,1)$, so $x-1=qn^2(1+h)$ and $y-1=2qn^2$. Replacing $x,y$ in the numerator of $M$ by $x-1,y-1$ decreases it. Since $((x-1)/x)^{3/2}>0.99999$ when $x\ge10^6$,
$$
M>0.99999\,\frac{2(2+h)}{(1+h)^{3/2}}\frac{q^{3/2}}d,\qquad
h^2=\frac{q^3(1+h)}{x-1},\qquad
\lambda\ge\frac{2}{1+h}-\frac1x .
$$

* For $q\ge36$, $M>2.1q^{3/2}/d$ and the total subtracted in (5) is less than $3Z+5.5$. By (2) and $d\le q$ it suffices to have $2.1\sqrt q>3\log q+1.3+9/q$. This holds at 36 and the difference increases thereafter.
* For $7\le q\le35$, $h<0.3$, so $M>3q^{3/2}/d$ and $\lambda>1.53$. The subtraction is less than $3Z+4.55$. It suffices that $3\sqrt q>3\log q+0.35+9/q$, true at 7 with increasing difference thereafter.
* For $2\le q\le6$, $h<0.03$, so $M>3.8q^{3/2}/d$ and again the subtraction is less than $3Z+4.55$. For $q=2,3,4,5,6$ respectively, lower bounds on $M$ are $10.74,9.87,15.19,10.62,27.92$, while upper bounds on the subtraction from (2) are $8.40,8.15,9.01,7.43,10.23$.

Thus (5) is strictly positive in every case.

## 6. Finite check

Run `node finite.js` in the directory containing [finite.js](finite.js). The program sieves every integer below $2\cdot10^6$ and evaluates prefix sums for $q\ge2$, $n>q$, $x<10^6$. The sieve covers $y<2x$. For $p=2^k v$ with $1\le v<2$, use
$$
\log p=k\log2+2\operatorname{atanh}\frac{v-1}{v+1},
\qquad\log2=2\operatorname{atanh}(1/3).
$$
At scale $D=2^{36}$, summing the first ten terms of $2D\sum_{i\ge0}z^{2i+1}/(2i+1)$ for $0\le z\le1/3$ with each rational term rounded down loses less than 10 units plus a tail bounded by $2D/(21\cdot3^{21}(1-1/9))<1$. Thus the upper endpoint for $D\log p$ is obtained by adding $11(k+1)$ to the computed lower endpoint. All logarithm bounds, weighted sums and final comparisons use exact integers. For each endpoint $t$, each coefficient $t-j$ in $\log U_q(t)$ is nonnegative. Substituting lower endpoints for $4\log U_q(n(n+q))$ and upper endpoints for $\log U_q(2n^2)$ certifies a lower bound for their difference.

The run checked **10,751** pairs, including **5,355** with $n+q$ even. The largest modulus was 78 and the largest $n$ was 706. The smallest certified lower bound on $4\log U_q(n(n+q))-\log U_q(2n^2)$ was $27789094474895/68719476736>0$ at $(q,n)=(2,3)$.

This establishes the forward comparison assuming Dirichlet GRH. Identifying the comparison with the behavior of a specific machine requires a separate implementation argument.
