# Recurrent near-equalities for an integer sum attached to a real Dirichlet character

**Research draft · 26 December 2026**  
On-paper argument for review. The case of conductor three at level zero comes from the earlier integer recurrence. This draft gives a different proof and treats a growing interval of levels. No hypothesis about the location of nonreal zeros is used.

## 1. An integer sequence

Let $\chi$ be a real primitive nonprincipal Dirichlet character of conductor $q>1$. Write $C_\chi=1/L(1,\chi)>0$. Define a multiplicative function $a_\chi$ by $a_\chi(1)=1$ and

$$
a_\chi(p^k)=1-\chi(p)\quad(k\ge1).
$$

Thus every value is a nonnegative integer. A prime with $\chi(p)=1$ makes the value zero, each distinct prime with $\chi(p)=-1$ contributes a factor two, and a prime dividing the conductor contributes a factor one. Set

$$
 A_\chi(x)=\sum_{n\le x}a_\chi(n),\qquad
 E_\chi(n)=A_\chi(n)-C_\chi n.
$$

At $q=3$, $C_\chi=3\sqrt3/\pi$. The summand is zero on multiples of a prime $1\bmod 3$, and elsewhere it is $2$ raised to the number of distinct prime factors $2\bmod 3$.

One can compute $A_\chi$ recursively with no analytic input. The divisor identity $\sum_{d\mid n}\chi(d)a_\chi(n/d)=1$ follows on prime powers by a geometric sum, and hence by multiplicativity. Summing it to $x$ gives

$$
 A_\chi(x)=\lfloor x\rfloor-\sum_{2\le d\le x}\chi(d)A_\chi(x/d).
$$

All arguments on the right are smaller, and $A_\chi(x)=0$ for $0\le x<1$.

**Theorem.** Suppose $L(s,\chi)$ has no real zero in $0<s<1$. Fix $0<\delta<1$ and $0<\eta<1/2$. For every sufficiently large real $Y$ and **every real level** $t$ with $|t|\le Y^{1/2-\eta}$, some integer $n\in[Y^{1-\delta},Y]$ satisfies

$$
                 t-C_\chi<E_\chi(n)\le t.                         \tag{1}
$$

The threshold on $Y$ is uniform in $t$. The integer $n$ may depend on $t$.

**Unconditional cases.** The theorem applies to the real primitive characters of conductors $3,4,5,8$. For $3,4$ the nonzero residues in a period have signs $+,-$. Pair the two terms in each period of the Dirichlet series. For the even characters of conductors $5,8$ the nonzero signs are $+,-,-,+$ on equally spaced residues, giving positive period sums by strict convexity of $u^{-s}$ for real $s>0$. For the odd primitive character of conductor $8$ the signs are $+,+,-,-$, again giving positive sums. The Dirichlet series converges for real $s>0$ by cancellation over each period. At conductor four $C_\chi=4/\pi$.

In particular, for each fixed $\epsilon>0$ and conductor three, every sufficiently late interval $[X,X^{1+\epsilon}]$ contains an integer with

$$
       -\frac{3\sqrt3}{\pi}<A_\chi(n)-\frac{3\sqrt3}{\pi}n\le0 .
$$

## 2. Why a nonreal pole survives

The local geometric series gives

$$
 \sum_{n\ge1}\frac{a_\chi(n)}{n^s}
 =\frac{\zeta(s)}{L(s,\chi)}\qquad(\Re s>1).
$$

Put $H(x)=A_\chi(x)-C_\chi\lfloor x\rfloor$. For $x\ge1$ this is $E_\chi(\lfloor x\rfloor)$. Its Mellin transform is

$$
 M(s)=\int_1^\infty H(x)x^{-s-1}\,dx
   =\frac{\zeta(s)}s\left(\frac1{L(s,\chi)}-C_\chi\right).
$$

The pole at one cancels. There is no positive real pole under the stated real-axis hypothesis. The meromorphic function $M$ has a nonreal pole of real part at least $1/2$. Indeed, let $N_\chi(T)$ and $N_\zeta(T)$ count zeros in the open strip with $0<\Im s\le T$, with multiplicity. The classical Riemann–von Mangoldt formulas for a fixed real primitive character and for zeta give

$$
 N_\chi(T)-N_\zeta(T)=\frac{T}{2\pi}\log q+O_q(\log(2T)).
$$

Thus some zero of $L$ has greater multiplicity than the zero of $\zeta$ at that point, allowing multiplicity zero for $\zeta$. Reflection in the critical line preserves both multiplicities. Choose such a point in the closed right half of the strip. There the first summand in $M$ has an uncancelled pole. The subtracted summand is regular there. This comparison needs no assumption that the two zero sets are disjoint.

## 3. Both signs in each power interval

We give details because infinitely many sign changes without control of the gaps would not give (1).

Fix $0<\alpha<\alpha'<1/2$ and $0<A<B$. For each of the two signs we claim that every sufficiently late interval

$$
          A\log X\le u\le B\log X
$$

contains a point with $\pm H(e^u)>e^{\alpha u}$. Let $a>2$ be a large real number, $r=a-\alpha'$ and $d=a-2$. The pole found above is at distance $<r$ from $a$ for all large $a$. Choose $a$ so that the nearest poles form a single conjugate pair. Equal distances from two locations other than conjugates exclude at most one real center per pair. All poles within radius $r$ are nonreal. We impose one further lower bound on $a$ below.

Let $D<r$ be this nearest distance, $m$ the order at either nearest pole and $\theta$ the argument of the vector from the nearest pole in the upper half-plane to $a$. In particular $\theta$ is not a multiple of $\pi$. Expansion of the two principal parts of $M(a-z)$ gives

$$
 D^k k^{1-m}[z^k] M(a-z)
      = 2\Re(c e^{-ik\theta})+o(1),\qquad c\ne0 .
$$

Indeed the order-$m$ term contributes a nonzero constant times $\binom{k+m-1}{m-1}$ times the inverse $k$th power of the pole location in $z$. Lower orders contribute lower powers of $k$. After removal of the two principal parts the remainder is holomorphic on a larger disk. The sinusoid takes values of either sign bounded away from zero at bounded gaps. In the periodic case use its zero mean and nonvanishing. In the irrational case use a finite subcover by translates of a suitable open arc under rotation.

On the other hand

$$
 r^{k+1}[z^k]M(a-z)
   =\int_0^\infty H(e^u)e^{-\alpha' u}
      \frac{r^{k+1}u^k e^{-ru}}{k!}\,du.                              \tag{2}
$$

Take $k+1=d(A+B)\log X/2+O(1)$, choosing the bounded adjustment for the desired sign. The left side of (2) then tends to infinity in magnitude with that sign since $r>D$.

To check the tails use $a_\chi(n)\le\tau(n)$, hence $|H(e^u)|\ll e^{2u}$. The absolute contribution outside the prescribed interval is bounded by a constant times $(r/d)^{k+1}$ times the outside probability for a gamma variable of shape $k+1$ and rate $d$. Relative to its mean the two endpoints tend to $2A/(A+B)<1$ and $2B/(A+B)>1$. The gamma Chernoff bound has exponent $v-1-\log v$ at a relative endpoint $v$. Thus the probability is $O(\exp(-c_0(k+1)))$ for a fixed $c_0>0$ depending only on $A,B$. Choose the initial center $a$ large enough that $\log(r/d)<c_0$. This makes the tails tend to zero. If the desired signed inequality failed throughout the interval, the signed integral there would be at most one, since the density in (2) has mass one. This proves the claim.

## 4. Recovering a prescribed level

Choose $1/2-\eta<\alpha<1/2$. Take two disjoint closed subintervals of positive length in

$$
 \left(\max\{1-\delta,(1/2-\eta)/\alpha\},1\right).
$$

Apply Section 3 with $X=Y$ and with $A,B$ the endpoints of each subinterval. Use the earlier interval for the positive excursion and the later one for the negative excursion. Taking integer parts yields $n_1<n_2$ in $[Y^{1-\delta},Y]$ with

$$
         E_\chi(n_1)>Y^{1/2-\eta},\qquad E_\chi(n_2)<-Y^{1/2-\eta} .
$$

For any target $t$ in (1), choose the first $n>n_1$ with $E_\chi(n)\le t$. Its predecessor is strictly above $t$, and

$$
        E_\chi(n)-E_\chi(n-1)=a_\chi(n)-C_\chi\ge-C_\chi .
$$

This proves (1) simultaneously for the whole interval of levels. In particular there are at least $2Y^{1/2-\eta}/C_\chi$ distinct integers attaining the inequalities as $t$ varies, since any one integer covers an interval of length $C_\chi$. This count concerns the union over the levels. At a single level the theorem guarantees at least one hit.

To get the stated power interval take $Y=X^{1+\epsilon}$ and $\delta=\epsilon/(1+\epsilon)$. With $\eta<\epsilon/(2+2\epsilon)$ the admissible levels even include $[-\sqrt X,\sqrt X]$.

## Scope and comparison

The proof uses classical zero counting and a localized Mellin oscillation argument. The result concerns recurrence in power intervals. It gives neither a first effective cutoff nor a bound at every integer. It does not imply the generalized Riemann hypothesis. A literature comparison should check quantitative oscillation theorems for quotients of Dirichlet functions and short-interval variants of Landau's oscillation theorem before any priority claim.

**Standard background.** The analytic continuation, functional equations and zero counts are the classical results for zeta and primitive Dirichlet functions, as in H. Davenport, *Multiplicative Number Theory*, and E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, revised by D. R. Heath-Brown.
