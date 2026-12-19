# How many anchors do the half-scale odd rows need?

**Paper proof.** The [companion Lean work](URH_SPARSE_ANCHORS.md) checks the obstruction for the project's two-wave family, the estimates for the actual odd values and the sparse tests. The general growth classification and the sharp threshold below have not been formalized in Lean.

Write $x_j=\zeta(2j+3)-1$ for $j\ge0$. For a real sequence $y$ with $y_j\ge0$, suppose just the half-scale identities of [AnchorRows](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/AnchorRows.lean) hold at every order,

$$
 \sum_{j\ge0}\binom{2j+2}{2m+1} 2^{-2j-2}y_j=3^{-2m-2}\qquad(m\ge0).
 \tag{H}
$$

Define the reciprocal samples $f_j(y)=1/(1+y_j)$ and

$$
 \Delta_k f=\sum_{j=0}^k(-1)^j\binom{k}{j} f_j,\qquad
 L(y)=\limsup_{k\to\infty}\frac{\log(1+|\Delta_k f(y)|)}{k^{1/3}} .
$$

## Statement

If $L(y)$ is finite, then $y$ differs from $x$ by a sum of finitely many [cosine modes](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/SineRows.lean)

$$
 y_j=x_j+\sum_{n=1}^{r} b_n\,\frac{(-1)^{j+1}(2\pi n)^{2j+2}}{(2j+2)!}
 \qquad(b_n\in\mathbb R).
 \tag{1}
$$

The zero perturbation has $L=0$. Otherwise, with $r$ the largest index with $b_r\ne0$, one has exactly

$$
 \boxed{ L(y)=3(\pi r)^{2/3}. }
 \tag{2}
$$

Conversely every nonnegative sequence of the form (1) satisfies (H), has finite $L$ and obeys this formula. Such sequences also satisfy the unit-scale odd rows. This yields three consequences.

* Below $3\pi^{2/3}$, **no anchor is needed**. The only possible sequence is $x$. Even a polynomial bound on the reciprocal differences suffices. For the actual samples Lean gives the much stronger [bound](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHBaseline.lean) $2/(k+1)$ via `zeta_major` and `major_bound`.
* Below $3(\pi(r+1))^{2/3}$, agreement with $x$ at any $r$ distinct indices suffices. Fewer than $r$ prescribed coordinates do not suffice in general.
* At the first threshold one can have an arbitrarily small perturbation in relative error with any one prescribed $1+y_j$ rational. This assertion concerns the comparison sequence.

## 1. Reflection from the half-scale rows

Taking the diagonal term $j=m$ in (H) gives the exponential estimate

$$
 0\le y_j\le\frac{(4/9)^{j+1}}{2j+2}.
$$

The same bound holds for $x$ by its half-scale identity. Put $q=4/9$, $d_j=y_j-x_j$, and define $D(t)=\sum_{j\ge0}d_jt^{2j+2}$. Its radius $R$ is at least $3/2$. It is even and $D(0)=0$. Every odd Taylor coefficient of $D$ about $1/2$ vanishes by subtracting (H) for the two sequences and multiplying the row of order $m$ by $2^{2m+1}$. These expansions are inside the disk of convergence. Hence

$$
 D(t)=D(1-t)=D(t-1)\quad\text{near }1/2 .
 \tag{3}
$$

## 2. A vertical strip from reciprocal differences

Let $h_j=f_j(y)-f_j(x)$ and $e_j=h_j+d_j$. The exact identity
$h_j=-d_j/[(1+y_j)(1+x_j)]$ gives

$$
 |e_j|\le C q^j |d_j|.
 \tag{4}
$$

Write $H(t)=\sum h_jt^{2j+2}$ and $E(t)=\sum e_jt^{2j+2}$. Thus $D=E-H$ initially. The radius of $E$ is at least $R/\sqrt q$. For $A>L(y)$ with $A>0$, the unconditional bound at $x$ gives $|\Delta_k h|\le C_A e^{A k^{1/3}}$ for every $k$, including the finitely many initial indices by enlarging the constant.

The generating function identity

$$
 H(t)=\frac{t^2}{1-t^2}\sum_{k\ge0}\Delta_k h
          \left(\frac{-t^2}{1-t^2}\right)^k
 \tag{5}
$$

holds near zero. Indeed $\sum_{k\ge j}\binom{k}{j}z^k=z^j/(1-z)^{j+1}$, and the sums interchange absolutely for $|z|$ small because $h_j$ is bounded. Substitute $z=-t^2/(1-t^2)$. The right side in (5) continues $H$ to $\Re(t^2)<1/2$, which contains the strip $S=\{|\Re t|<3/5\}$.

## 3. Analytic continuation by one step of the reflection

If $R$ were finite, $E-H$ would continue $D$ to $S\cap\{|t|<R/\sqrt q\}$. This agrees with the original germ by the identity theorem on the central intersection. Translate this piece by every integer. Only consecutive strips overlap. On each overlap the two definitions agree by (3) and the identity theorem, since the overlap of the two truncated strips is convex and contains the corresponding half-integer. These pieces cover the full disk $|t|<R/\sqrt q$. For any point of that disk subtract a nearest integer to its real part, which cannot increase its modulus. The resulting point belongs to the central piece. This gives a larger disk of analyticity of the original germ, contradicting $R$.

Thus $D$ is entire, and (3) holds globally. In particular $D$ is one-periodic. Equations (4) and (5) give $D=E-H$ throughout $S$.

## 4. The exact exponential type bound

Let $r_t=|t|$ and $z=-t^2/(1-t^2)$. Uniformly for $|\Re t|\le1/2$ as $r_t\to\infty$,

$$
 -\log|z|=\frac12\log\left(1+\frac{1+2r_t^2-4(\Re t)^2}{r_t^4}\right)
   = r_t^{-2}+O(r_t^{-4}).
$$

For $0<\eta<1/2$ and $r_t$ sufficiently large, split off $e^{-\eta k/r_t^2}$ in the series (5). The remaining exponential is bounded by the maximum over $u\ge0$ of

$$
 \exp\left(Au^{1/3}-\frac{(1-2\eta)u}{r_t^2}\right).
$$

The maximum occurs at $u=(A r_t^2/(3(1-2\eta)))^{3/2}$ and is $\exp(2A^{3/2}r_t/(3\sqrt{3(1-2\eta)}))$. The remaining geometric sum is $O_\eta(1+r_t^2)$. The prefactor in (5) has modulus $|z|<1$. Letting $A$ approach $L(y)$ from above and $\eta$ approach zero, we get for every $\tau>2L(y)^{3/2}/(3\sqrt 3)$

$$
 |H(t)|\le C_\tau e^{\tau |t|}\qquad(|\Re t|\le1/2).
$$

The error $E$ needs a growth estimate too. Let $M(r)=\max_{|t|\le r}|D(t)|$ and fix $\sqrt q<\theta<1$. By Cauchy's coefficient bound on the circle of radius $\theta r$, for $r>0$,

$$
 \max_{|t|\le r}|E(t)|
 \le C M(\theta r)\theta^{-2}\sum_{j\ge0}(q/\theta^2)^j
 = C' M(\theta r).
$$

Periodicity moves every point to the central half-width strip without increasing its modulus. Consequently $M(r)\le C_\tau e^{\tau r}+C'M(\theta r)$. After division by $e^{\tau r}$, the coefficient of $e^{-\tau\theta r}M(\theta r)$ is less than $1/2$ for all sufficiently large $r$. Iterate until the radius is in a fixed compact interval. This proves $M(r)\ll_\tau e^{\tau r}$.

## 5. Counting the surviving modes

For $n\in\mathbb Z$ integrate $D(t)e^{-2\pi i n t}$ over a real unit interval. The integral is unchanged if the interval is translated vertically, by Cauchy's theorem and cancellation of the two vertical sides. At a positive frequency $n$ shift down by $iT$, and at a negative frequency shift up by $iT$. The modulus is $O_\tau(e^{(\tau-2\pi|n|)T})$. Thus all Fourier coefficients with $2\pi|n|>2L(y)^{3/2}/(3\sqrt 3)$ vanish.

Equivalently, $D$ descends under $w=e^{2\pi i t}$ to a holomorphic function on $\mathbb C^\times$, whose Laurent coefficients are the integrals just computed. Its Laurent series is finite. Evenness, reality on the real axis, and $D(0)=0$ now give

$$
 D(t)=\sum_{n=1}^r b_n(\cos(2\pi n t)-1),\qquad
 2\pi r\le 2L(y)^{3/2}/(3\sqrt3)
$$

when the sum is nonempty. Comparing Taylor coefficients yields (1) and the lower bound in (2).

## 6. Sharpness and the number of anchors

Conversely a cosine mode in (1) has zero odd rows about both $1/2$ and $1$, by symmetry about those points. Nonnegativity gives $|h_j|\le |d_j|$. For $r\ge1$ put $u=2\pi r$. The central binomial coefficient is the largest of the $2j+1$ coefficients of $(1+X)^{2j}$, so $(2j+2)!\ge 4^j(j!)^2$. Therefore

$$
 \begin{aligned}
 |\Delta_k h|
 &\le C\sum_{j=0}^k\binom{k}{j}\frac{u^{2j+2}}{(2j+2)!}\\
 &\le C u^2\sum_{j\ge0}\frac{(\pi^2 r^2 k)^j}{(j!)^3}
 \le C u^2 \exp\left(3(\pi^2 r^2 k)^{1/3}\right).
 \end{aligned}
$$

The last inequality keeps just the diagonal terms of the cube of the exponential series at $(\pi^2r^2 k)^{1/3}$. Add the bounded true differences to obtain the upper bound in (2).

If $r$ sample indices $j_1<\cdots<j_r$ agree with $x$, the linear system in (1) has matrix $(n^{2j_i+2})_{i,n=1}^r$ up to nonzero row factors. A nontrivial row dependence would give a real polynomial with at most $r$ monomials vanishing at $1^2,\ldots,r^2$. Dividing out the lowest power and using Rolle's theorem inductively bounds the number of distinct positive roots by $r-1$. Thus every coefficient vanishes.

With fewer than $r$ anchors choose a nonzero vector in the null space. Scale it by a sufficiently small nonzero real constant to preserve positivity, since $x_j\ge2^{-2j-3}$ and each mode divided by this lower bound tends to zero by factorial decay. In particular with one mode and no prescribed anchors its value at a fixed index never vanishes. An arbitrarily small nonzero scalar can therefore make $1+y_j$ rational at that index by density of $\mathbb Q$. This proves sharpness.

## Consequence for the project

The analytic condition $L(y)<3\pi^{2/3}$ together with nonnegativity and (H) is an alternative to the eventual even-row identity for identifying the true sequence. For each fixed $k$, irrationality of $\zeta(2k+3)$ is equivalent to the nonexistence of such a sequence with $1+y_k\in\mathbb Q$. Uniqueness still leaves that arithmetic assertion to prove. The growth assumption here is much weaker than the subpower energy bound used for RH. For the actual values the former is unconditional, while the latter remains open.
