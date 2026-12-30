# Can the passed Collatz estimates force δ = 1?

> Historical checkpoint from December 2026. See the [frontier and current evidence](../README.md) for the later bounds.

**30 December 2026 · Mathematical synthesis · Paper proof, pending Lean verification**

The checked conclusion is that the fraction of positive starts reaching 1 has a limit $\delta$ with $0<\delta\le1$. Combining the estimates inside the packages gives two further conclusions on paper.

- **One counterexample would force a positive deficit.** Every positive target $a$ coprime to 3 has an ordinary predecessor set of natural density at least $c_*/a$, for the same constant $c_*>0$. In particular, $\delta=1$ is equivalent to full Collatz.
- **There is a finite test at each scale.** Among $1\le n\le2^m$, the fraction reaching 1 within $8m$ ordinary steps tends to $\delta$. At the central time $\lfloor 3m\log 2/\log(4/3)\rfloor$ it tends to $\delta/2$. Consequently, a limiting upper frequency of at least one half at the central time would suffice for full Collatz.

I have not proved this last inequality. A related density-one conclusion holds for entry into **any growing interval** $[1,Y]$ within the appropriate time window. The distinction between that event and hitting 1 is the remaining issue.

## 1. What the checked inputs say

Use the ordinary map $C(n)=n/2$ on even inputs and $3n+1$ on odd inputs. Write $H(n)=n/2$ or $(3n+1)/2$ for the [shortcut map](https://github.com/randogelist/attack-on-stokes/blob/d83693274cca2e497035bd1acbef6b04b819b48a/Local_bin/CollatzDeltaOne/CollatzAP.lean#L9-L14). Each $H$ step consists of one or two $C$ steps. The only omitted values are even numbers of the form $3n+1\ge4$, so the two maps agree on eventual arrival at 1. Counts use positive integers, include the upper endpoint and allow time zero. All logs are natural unless a base is displayed.

Let $B_a=\{n:\exists j\ge0,\ H^j(n)=a\}$ and $P_a=\{n:\exists j\ge0,\ C^j(n)=a\}$. In particular $B_1=P_1$. For any set $E$ write $d(E)$ for its natural density when it exists.

| Recorded input | What is used below |
|---|---|
| [Positive.Trimmed.main](https://github.com/randogelist/attack-on-stokes/blob/d83693274cca2e497035bd1acbef6b04b819b48a/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Trimmed/main.lean#L13-L18) and its [statement](https://github.com/randogelist/attack-on-stokes/blob/d83693274cca2e497035bd1acbef6b04b819b48a/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Spine/Statement.lean#L29-L33) | The limit $\delta=d(P_1)$ exists and is positive. |
| [Raw](https://github.com/randogelist/attack-on-stokes/blob/d83693274cca2e497035bd1acbef6b04b819b48a/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Spine/Raw.lean#L6-L11), [sample](https://github.com/randogelist/attack-on-stokes/blob/d83693274cca2e497035bd1acbef6b04b819b48a/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Spine/Uniform.lean#L15-L25) and [histogram](https://github.com/randogelist/attack-on-stokes/blob/d83693274cca2e497035bd1acbef6b04b819b48a/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Spine/Histogram.lean#L14-L19) | On each dyadic interval a signed residue estimate is uniform over every predicate on a short forward endpoint. The histogram proof uses [raw_of_mix](https://github.com/randogelist/attack-on-stokes/blob/d83693274cca2e497035bd1acbef6b04b819b48a/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Spine/RawMix.lean#L141) before passing to the weighted estimate. |
| [Survival](https://github.com/randogelist/attack-on-stokes/blob/d83693274cca2e497035bd1acbef6b04b819b48a/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Spine/Survival.lean#L228-L231), [Rate](https://github.com/randogelist/attack-on-stokes/blob/d83693274cca2e497035bd1acbef6b04b819b48a/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Spine/Rate.lean#L192-L197) and [Close](https://github.com/randogelist/attack-on-stokes/blob/d83693274cca2e497035bd1acbef6b04b819b48a/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Spine/Close.lean#L19-L63) | One residue class carries a uniform positive amount of legal inverse mass at all sufficiently large depths. Section 3 transports it to arbitrary eligible targets. |
| [UniformPrefixBound](https://github.com/randogelist/attack-on-stokes/blob/5145acb9214828bea4fa22f2f144bf5999a012ed/Local_bin/CollatzUniformPrefixBound/CollatzUniformPrefixBound/main.lean#L15-L35) | For $X,Y\ge1$ integral, at most $K_0XY^{-\alpha}$ starts through $X$ stay above $Y$ forever, with $\alpha=0.05001$ and a fixed existential $K_0$. |

The first three rows use the source at [d83693274cca](https://github.com/randogelist/attack-on-stokes/commit/d83693274cca2e497035bd1acbef6b04b819b48a), with native run 52822935168. The last row uses its own passed revision. The arguments that follow are mathematical deductions from the inputs. I have not run a new Lean build or an independent kernel audit.

## 2. A counting recurrence and existence of densities

Put $a_0=\log2$, $c_0=\log(3/2)$, $\mu=(a_0-c_0)/2=\log(4/3)/2$ and $\sigma=(a_0+c_0)/2=\log(3)/2$. For a fixed nonempty finite target set $D$, define

$$
T_D(n)=\inf\{j\ge0:H^j(n)\in D\},\qquad
p_t(x)=e^{-x}\#\{1\le n\le e^x:T_D(n)\le t\}.
$$

Write $p_\infty$ for the normalized count of eventual hits, with failures excluded. For all integers $t\ge1$ the following holds uniformly in $t$ as $x\to\infty$.

$$
p_t(x)=\tfrac12 p_{t-1}(x-a_0)+\tfrac12 p_{t-1}(x+c_0)+O_D(x^{-3}).
\tag{1}
$$

For eventual hits use $p_\infty$ on both sides. The same stationary equation holds for any set $E$ satisfying $n\in E\iff H(n)\in E$.

**Why the residue estimate applies.** On $2^l<n\le 2^{l+1}$ let $k=\lfloor l/2\rfloor$. For large $l$, every point through time $k$ exceeds $\max D$ since $H^j(n)\ge n/2^j$. The event $T_D(n)\le u$ is empty for $u<k$, and otherwise is a predicate on $H^k(n)$ with $u-k$ steps remaining. For eventual hits or invariant sets one simply tests the endpoint. Thus [Raw](https://github.com/randogelist/attack-on-stokes/blob/d83693274cca2e497035bd1acbef6b04b819b48a/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Spine/Raw.lean#L6-L11) applies even when the time budget changes from one shell to the next. It bounds the sum of $3\mathbf1_{n\equiv2\bmod3}-1$ over the marked portion of any partial shell by $K2^l/(l+1)^3$.

Summing through $Z$ gives an error $O_D(Z/(\log Z)^3)$, uniformly in the budget. Split the shell indices halfway to $\log_2 Z$. The early part is $O(\sqrt Z)$ by trivial counting and the late part is a geometric sum divided by a quantity of order $(\log Z)^3$.

**The counting step.** For $X=e^x$, even starts give endpoints $n\le X/2$. Odd starts give exactly the endpoints $n\equiv2\bmod3$ through $(3X+1)/2$. A time-zero hit can change the recursion by at most $\#D$ starts. Moving the odd cutoff to $3X/2$ costs at most one. Replacing the marked residue count by one third of the full marked count, then dividing by $X$, gives (1).

**Why the stationary equation gives a limit.** Write $f=p_\infty$ or the normalized count of an invariant set, and $r(x)=f(x)-[f(x-a_0)+f(x+c_0)]/2$. Then $r$ is integrable since it vanishes far to the left and is $O(x^{-3})$ at $+\infty$. Also $0\le f\le1$. For $v\ge u$, counting the integers between the cutoffs gives $|f(v)-f(u)|\le 2(v-u)+e^{-u}$. Hence from any sequence $x_i\to\infty$ one can extract a locally uniformly convergent subsequence of translates $f(x_i+\cdot)$ by a diagonal argument on rational grids.

Every limiting function $g$ is continuous, bounded and satisfies $g(z)=[g(z-a_0)+g(z+c_0)]/2$. Iterating $j$ times averages over the binomial distribution on $z-ja_0+k(a_0+c_0)$. Comparing that distribution with its shift by one index gives

$$
|g(z+a_0+c_0)-g(z)|
\le 2\|g\|_\infty\max_k 2^{-j}\binom jk\longrightarrow0.
$$

The bound follows by summing the absolute differences of adjacent binomial probabilities, which increase then decrease. The period $\log3$ now implies the period $\log2$ by the averaging equation. Their ratio is irrational, so $g$ is constant. To identify that constant, integrate the equation for $r$.

$$
\int_{-\infty}^{U}r(x)\,dx
=\tfrac12\int_{U-a_0}^{U}f(x)\,dx
-\tfrac12\int_U^{U+c_0}f(x)\,dx .
$$

Along each subsequence the right hand side tends to $\mu g(0)$. The left hand side has a unique limit and $\mu>0$. Thus $f$ converges. This proves existence of a natural density for every $B_a$, for every finite union of such sets and for every union of orbit components. It also covers ordinary $P_a$, because the only extra possible hit is a skipped odd update. If $a\equiv4\bmod6$ then $P_a=B_a\cup B_{(a-1)/3}$, and otherwise $P_a=B_a$.

## 3. Transporting positivity to any target coprime to 3

**Claim.** There is an absolute $c_*>0$ such that $d(P_a)\ge d(B_a)\ge c_*/a$ whenever $a\ge1$ and $3\nmid a$. The restriction matters. When $3\mid a$ the shortcut predecessors are just $2^j a$, a set of density zero.

**A single good residue.** For a length $t$ parity word $w$, let $i$ be its number of odd departures and $o(w)\ge0$ its affine offset. The [legal mass](https://github.com/randogelist/attack-on-stokes/blob/d83693274cca2e497035bd1acbef6b04b819b48a/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Spine/Base.lean#L10-L20) of a set of words at terminal value $b$ sums $3^i/2^t$ over words satisfying $2^t b\equiv o(w)\pmod{3^i}$. Denote the mass of all words by $M_t(b)$. The checked estimates give

$$
\operatorname{mass}(\mathrm{good}_t,b)\le V_t(b)\le M_t(b),\qquad
V_t(b)\le V_{t+1}(b)+K/(t+1)^2
$$

for every $b$ and all $t\ge N$, with common constants. Fix $T\ge\max(N,2)$ with $K/T\le1/4$. The theorem [high](https://github.com/randogelist/attack-on-stokes/blob/d83693274cca2e497035bd1acbef6b04b819b48a/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Spine/Survival.lean#L228-L231) supplies $3\nmid y$ with good mass at least $1/2$ at depth $T$. Since $i\le T$, that mass is unchanged throughout $b\equiv y\pmod{3^T}$. Summing the losses gives

$$
M_t(b)\ge V_t(b)\ge 1/2-K/T\ge1/4\qquad(t\ge T).
\tag{2}
$$

The uniform quantifier over terminal values in [rate](https://github.com/randogelist/attack-on-stokes/blob/d83693274cca2e497035bd1acbef6b04b819b48a/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Spine/Rate.lean#L192-L197) is essential.

**Choose a predecessor which cannot return to itself.** Suppose $3\nmid a$. Pick $0\le j<6$ so that $s=2^j a\equiv2\pmod9$. The two distinct shortcut predecessors of $s$ are $2s$ and $(2s-1)/3$. Both are positive and coprime to 3. At most one is periodic, since a periodic point mapping to $s$ would have to be its unique predecessor on the cycle containing $s$. Choose a nonperiodic one $z$. Then $z\le64a$.

Set $P=2\cdot3^{T-1}$. The checked [reach_bounded](https://github.com/randogelist/attack-on-stokes/blob/d83693274cca2e497035bd1acbef6b04b819b48a/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Spine/Orbit.lean#L89-L105) visits all units modulo $3^T$ as $4\cdot2^k$ for $0\le k<P$. Apply it to the residue $4yz^{-1}$. Thus $b=2^kz\equiv y\pmod{3^T}$, and $b\le2^{P+5}a$. It reaches $z$, hence $a$. It cannot be periodic since then $z$ would be periodic.

**Count actual, distinct starts.** By the [backward construction](https://github.com/randogelist/attack-on-stokes/blob/d83693274cca2e497035bd1acbef6b04b819b48a/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Spine/Orbit.lean#L112-L159) every legal word yields a start $n$ such that

$$
H^t(n)=b,\qquad 2^t b=3^i n+o(w),\qquad
1\le n\le2^t b,\qquad \frac1n\ge\frac{3^i}{2^t b}.
$$

Indeed each reverse step is doubling or the permitted odd predecessor. At fixed $t$ different words give different starts because the forward parity sequence is determined by $n$. This is the general part of the [injectivity argument](https://github.com/randogelist/attack-on-stokes/blob/d83693274cca2e497035bd1acbef6b04b819b48a/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Spine/Orbit.lean#L173-L191). Different depths give disjoint sets as well. If a start reached $b$ twice, then $b$ would be periodic. Summing (2) over depths $T\le t\le q$ therefore gives

$$
\sum_{\substack{n\le b2^q\\ n\in B_b}}\frac1n\ \ge\ \frac{q-T+1}{4b}.
\tag{3}
$$

For any set of density $\rho$, partial summation gives $\sum_{n\le X,\ n\in E}1/n=\rho\log X+o(\log X)$. Apply this to $B_b$ using Section 2, divide (3) by $\log(b2^q)$ and send $q$ to infinity. Thus

$$
d(P_a)\ge d(B_a)\ge d(B_b)\ge\frac1{4b\log2}\ge\frac{c_*}{a},
\qquad c_*=\frac{1}{2^{P+7}\log2}.
\tag{4}
$$

The constant is very small and depends on a chosen witness to the rate theorem. No useful numerical approximation to $\delta$ is claimed. For the implication about $\delta$ alone, (3) already suffices because the full complement of $P_1$ has density $1-\delta$.

## 4. What a counterexample would imply

Let $m$ be the least positive start failing to reach 1, if one exists. Then $m>1$ is odd, since an even counterexample would halve to a smaller one. The bad target $a=H(m)=(3m+1)/2$ is coprime to 3. Every start in $B_a$ is bad, and every bad orbit stays above $m-1$. Combining (4) and the uniform prefix bound yields

$$
\boxed{\displaystyle \frac{2c_*}{3m+1}\ \le\ 1-\delta\ \le\
\min\{1,K_0(m-1)^{-0.05001}\}.}
\tag{5}
$$

This proves $\delta=1$ if and only if every positive integer reaches 1. The lower bound decays faster than the upper bound. These inequalities are compatible for large $m$. Raising the upper-bound threshold past $m-1$ would omit possible bad starts whose orbits reach $m$.

**Consequences for earlier packages.**

- Equation (4) supplies the mathematical content of [PredecessorDensity](https://github.com/randogelist/attack-on-stokes/blob/d83693274cca2e497035bd1acbef6b04b819b48a/Local_bin/CollatzDeltaOne/CollatzDensity.lean#L228-L236). For the [exclusive cutoff convention](https://github.com/randogelist/attack-on-stokes/blob/d83693274cca2e497035bd1acbef6b04b819b48a/Local_bin/CollatzDeltaOne/DensityCounts.lean#L70-L77), choose an integer strictly larger than $a/c_*$. The [ordinary equivalence](https://github.com/randogelist/attack-on-stokes/blob/d83693274cca2e497035bd1acbef6b04b819b48a/Local_bin/CollatzDeltaOne/CollatzDensity.lean#L278-L288) then makes upper density one of the successful parameters on $768t+763$ equivalent to full Collatz.
- In the [direct basin argument](https://github.com/randogelist/attack-on-stokes/blob/ea99c447ce81a3262f8e3ba7473e671f3e408165/attack-on-collatz/frontier-a-zero-density/DirectBasinClosure.lean#L294-L379), (4) supplies the predecessor premise. Thus cofinal smallness of the largest harmonic failure layer, $\liminf_N L_N=0$, is equivalent to $\delta=1$. The [earlier report](Collatz-endpoints.md) defines the layers. This is a match of mathematical definitions across projects, without a new Lean import bridge.
- The [valuation criterion](https://github.com/randogelist/attack-on-stokes/blob/13a95fe67273ee19c3ce58ecb1bb313ea6d4ac0d/Local_bin/Collatz/Valuation/BadMassEquivalence.lean) asks for cofinal vanishing of the harmonic bad fraction, which now converges to $1-\delta$. Its separate [natural-density premise](https://github.com/randogelist/attack-on-stokes/blob/13a95fe67273ee19c3ce58ecb1bb313ea6d4ac0d/Local_bin/Collatz/Valuation/NaturalDensity.lean#L86-L96) follows from (5). The mean valuation estimate itself remains open.
- The [finite inverse window and progression results](Quantitative-density-update.md) do not imply that the complement has zero mass. A relative density equal to $\delta$ on another progression preserves the unknown value.

**A further restriction on exceptional orbits.** Put two starts in the same component if their forward shortcut orbits meet. Every component has an odd minimum $r$, and applying (4) to $H(r)$ gives that component density at least $c_* /(2r)$. The union of the components with minimum greater than $Y$ stays above $Y$ forever. Its density is at most $K_0Y^{-\alpha}$. Summing first over finite subfamilies proves

$$
\sum_{\text{component minima }r>Y}\frac1r\le\frac{2K_0}{c_*}Y^{-\alpha},\qquad
\#\{r\in(Y,2Y]:r\text{ is a minimum}\}\le\frac{4K_0}{c_*}Y^{0.94999}.
$$

In particular the component densities sum to one by exhausting the minima. The deficit is precisely the sum of the densities of all components other than that of 1. This covers both additional cycles and divergent orbits.

## 5. How quickly does the successful fraction arrive?

Write $\Phi$ for the standard normal distribution function. For a fixed finite nonempty $D$, let $\delta_D$ be its eventual hit density from Section 2. For every fixed real $s$ I obtain

$$
p_{\lfloor x/\mu+s\sqrt x\rfloor}(x)
\ \longrightarrow\ 
\delta_D\,\Phi\!\left(\frac{s\mu^{3/2}}{\sigma}\right).
\tag{6}
$$

This counts all starts in the denominator, so the factor $\delta_D$ matters. Here is a proof using (1) with a bound on the total accumulated error.

**The auxiliary walk.** Let $U_0=x$, and let $U_j$ have independent increments $\xi=-a_0$ or $c_0$ with equal probability. Their mean is $-\mu$, their standard deviation is $\sigma$, and $\mathbb E e^\xi=1$. Fix $R>a_0$ large enough for (1), put $F=\inf\{j:U_j\le R\}$ and stop at $\nu=\min(F,t)$. Repeatedly applying (1) up to this bounded time gives

$$
\left|p_t(x)-\mathbb E\,p_{t-\nu}(U_\nu)\right|
\le K_D\,\mathbb E\sum_{j<\nu}U_j^{-3}
\le\frac{K_D}{2\mu(R-a_0)^2}.
\tag{7}
$$

For the second inequality use convexity of $V(u)=u^{-2}$ on the positive half-line. At $u>R$ the expected increase in $V$ is at least $V'(u)(-\mu)=2\mu/u^3$. Sum to $\nu$ and use $U_\nu\ge R-a_0$. This bound is uniform in $x$ and $t$. The walk represents the counting recurrence. It does not presume independent parities on actual long Collatz orbits.

**First passage for the walk.** Write $d=x-R$. For $d\to\infty$ and $t=\lfloor d/\mu+s\sqrt d\rfloor$, the ordinary central limit theorem for independent two-point variables gives $\Pr(U_t\le R)\to\Phi(s\mu^{3/2}/\sigma)$. Crossing earlier and returning above $R$ changes the probability by at most

$$
\Pr(R<U_t\le R+L)+e^{-L}\qquad(L>0).
$$

Indeed, conditional on $F=j\le t$ and $U_j$, the remaining independent increments have exponential moment one. By Markov's inequality the chance to end above $R+L$ is at most $e^{-L}$. For fixed $L$ the short interval has probability tending to zero by the same normal limit. Then let $L$ grow. This proves the identical limit for $\Pr(F\le t)$. Shifting $t$ by $o(\sqrt d)$ preserves it by monotonicity and continuity of $\Phi$.

**The boundary condition.** Keep $R$ fixed first. There are finitely many starts through $e^R$. Let $M_R$ be the largest finite arrival time among them, using zero if none arrive. On $F\le t-M_R$ the terminal value in (7) is $p_\infty(U_F)$, with $R-a_0\le U_F\le R$. On $F>t$ it is at most $(\#D)e^{-R}$. At $t=\lfloor x/\mu+s\sqrt x\rfloor$ the probability of the intervening window $t-M_R<F\le t$ tends to zero as $x\to\infty$. Now send $R\to\infty$. The boundary values converge uniformly to $\delta_D$ by Section 2 and the error in (7) vanishes. This proves (6) without an effective bound on $M_R$ or an assumption that all the small starts terminate.

### Conversion to ordinary steps

Let $T$ be the shortcut first hit time of 1 and $L$ the ordinary first hit time, both infinite on failure. For a successful start $n$, let $h$ count odd departures before shortcut time $T$. Then $L=T+h$ and

$$
0=\log n-T\log2+h\log3+E,\qquad
E=\sum_{\substack{j<T\\H^j(n)\ {\rm odd}}}\log\!\left(1+\frac{1}{3H^j(n)}\right).
$$

The pre-hit values are distinct, since a repeat would prevent a first hit. Thus $0\le E\le \frac13\sum_{i=1}^{T}1/i$. Solving gives the exact identity

$$
L=\left(1+\frac{\log2}{\log3}\right)T-\frac{\log n+E}{\log3}.
$$

Among successful starts through $e^x$, (6) gives $T=x/\mu+O_{\mathbb P}(\sqrt x)$, where the subscript means bounded in probability after scaling. Also $x-\log n=O_{\mathbb P}(1)$ because the fraction below $e^{x-A}$ is at most $e^{-A}$ before conditioning and $\delta>0$. Hence $E=o_{\mathbb P}(\sqrt x)$. Substitution in (6) for $D=\{1\}$ yields

$$
\boxed{\displaystyle
\frac{\#\{1\le n\le X:L(n)\le\lfloor 3x/(2\mu)+s\sqrt x\rfloor\}}{X}
\ \longrightarrow\
\delta\,\Phi\!\left(\frac{2s\mu^{3/2}}{\log6}\right),
\quad x=\log X.}
\tag{8}
$$

In particular, at $X=2^m$ the central times are about $4.81884m$ shortcut steps and $7.22826m$ ordinary steps. At the exact center each limit is $\delta/2$. For any fixed larger linear coefficient the limit is $\delta$, by taking arbitrarily large fixed $s$ and bounding above by eventual hits. For any smaller coefficient the limit is zero. Use the exact formulas at the center, since rounding a coefficient before multiplying by $m$ changes the asymptotic question.

## 6. A density-one result for growing targets

Let $Y\to\infty$ and $X/Y\to\infty$, and put $b=\log Y$, $x=\log X$, $d=x-b$. For the shortcut first entrance time $T_Y$ into $[1,Y]$ one can remove the factor $\delta_D$ in this setting.

$$
\frac{\#\{1\le n\le X:T_Y(n)\le\lfloor d/\mu+s\sqrt d\rfloor\}}{X}
\ \longrightarrow\ 
\Phi\!\left(\frac{s\mu^{3/2}}{\sigma}\right).
\tag{9}
$$

In particular the proportion tends to one with any budget at least $(1/\mu+\varepsilon)d$ for fixed $\varepsilon>0$. This strengthens the eventual entry estimate by specifying a time. The proof below treats $Y$ as variable throughout. Plugging $Y=1$ into it would violate its hypotheses.

**Parity fact.** Each length $k$ shortcut parity word selects one residue class modulo $2^k$. For the induction, shifting an input by $2^k$ preserves its first $k$ bits and changes the next endpoint by $3^i$, an odd integer, where $i$ is the number of odd departures. Thus the next bit splits each class in two. On a consecutive interval of $N$ integers the deviation in probability for any event of those $k$ bits from the fair-bit model is at most $2^k/N$ by counting full periods and the remainder. For the actual bits write $W_j$ for the sum of the corresponding log increments $-a_0,c_0$. The exact relation is $\log H^j(n)=\log n+W_j+E_j$ with $E_j\ge0$. Before and including first entrance, $E_j\le j/(3Y)$ since all departures used were above $Y$.

**Above the boundary $r=1.16b$.** Write $p^Y_t(u)$ for the fraction through $e^u$ entering by $t$, normalized as in Section 2. At every $u\ge r$ the error in (1) is $O(u^{-3})$ uniformly in $Y,t$, for large $b$. Here are details accounting for early entrance.

- In the residue count through $3e^u/2$, discard dyadic shells with lower log endpoint $v=l\log2<1.15b$. Their combined relative cost is $O(e^{1.15b-u})=O(e^{-u/116})$. The initial $Y$ possible immediate hits also cost exponentially little.
- In a remaining shell let $k=\lfloor l/2\rfloor$. Entry by $k$ requires $W_j\le b-v$ for some $j\le k$. The distance $v-b$ is at least $(1-1/1.15)v>0.130v$, whereas $\mu k\le\mu v/(2\log2)<0.104v$. For independent fair bits the chance of such a downward deviation is exponentially small in $v$. Indeed for each $1\le j\le k$ the bounded-increment estimate is at most $\exp[-2(0.026v)^2/(j(\log3)^2)]$, and summing over $j$ preserves exponential decay. This estimate follows also by bounding the centered exponential moment by $\cosh(\lambda\sigma)^j\le e^{j\lambda^2\sigma^2/2}$ and optimizing over $\lambda$.
- The full shell contains an integer number of parity periods, so the exceptional count applies to it exactly and bounds the count on each partial shell. Outside these exceptions the mark is empty or a predicate on the sampled endpoint as in Section 2. The exceptional counts are absorbed in the cubic error on each shell. Summing proves the stated uniform recurrence.

**Near the boundary.** Let $q_t(u)$ be the chance that the auxiliary walk started at $u$ reaches $b$ or below by $t$. When $u\le r$ and $d'=u-b\to\infty$, we have $\sup_t|p^Y_t(u)-q_t(u)|\to0$. To prove it, take $A=\lfloor1.2b\rfloor$ and $w=(d')^{1/4}$. The first $A$ bits differ from the fair law in total variation by at most $2^A/\lfloor e^u\rfloor=o(1)$ since $1.2\log2<1$. Also $\log n\ge u-w$ except for a fraction $O(e^{-w})$. Through the earlier of $A$ and first entry the log correction is at most $A/(3Y)<1$. For $t\le A$ this sandwiches the actual fraction as

$$
q_t(u+1)-o(1)\le p^Y_t(u)\le q_t(u-w)+o(1).
$$

For the left inequality, if the walk from $u+1$ crosses and the actual path has not yet crossed, the log correction bound forces it to cross by that step. The right inequality uses nonnegativity of the correction. The walk limits in Section 5 with distances $d'+1$ and $d'-w$ have the same continuous normal distribution under the centering and scaling for $d'$, because $w=o(\sqrt{d'})$. Convergence of distribution functions to a continuous limit is uniform, as is seen by a finite grid of quantiles and monotonicity. At $A$ even the lower probability tends to one since $d'\le0.16b$ and $1.2\mu>0.16$. This covers $t>A$ too. In particular the comparison holds uniformly for $u\in[r-a_0,r]$.

**Combining the two ranges.** When $x>r$, iterate the uniform recurrence until the earlier of time $t$ and first crossing of $r$. The walk probabilities $q_t$ satisfy the same recurrence exactly above $r$. The accumulated error is $O(b^{-2})$ by (7). Reaching the boundary gives the uniform comparison just proved. If time runs out first, the actual immediate-hit fraction is at most $e^{b-r}$ and the walk fraction is zero. This proves $\sup_t|p^Y_t(x)-q_t(x)|\to0$. The case $x\le r$ was handled directly. The first-passage limit of Section 5 now gives (9).

## 7. A concrete obstruction at binary scales

For $1\le n\le2^m$ put $h_m=\lfloor m\log2/\mu\rfloor$. Compare the two shortcut events of reaching $[1,m]$ by $h_m$ and reaching 1 by the same time. The second is a subset of the first. Since $\log m=o(\sqrt m)$, equations (9) and (6) give their limiting frequencies as $1/2$ and $\delta/2$. Consequently

$$
\boxed{\displaystyle
2^{-m}\#\{1\le n\le2^m:T_m(n)\le h_m<T_{\{1\}}(n)\}
\ \longrightarrow\ \frac{1-\delta}{2}.}
\tag{10}
$$

Here $T_m$ means first entry into $[1,m]$. With budget $5m$ the same difference tends to $1-\delta$. Both counts are finite computations with no test of infinite nontermination. Thus proving that the central difference is arbitrarily small at arbitrarily large scales would settle full Collatz. The proof of (9) uses a large lower cutoff to control the last part of the orbit. It gives no such control down to 1.

### Finite checks

The table gives direct integer counts for a few binary scales. The central budgets are floored only after multiplication by $m$. I computed the first hitting times by following each start until it first went below itself and then adding the previously computed times. All starts through $2^{20}$ reached 1 in this calculation. A bounded diagnostic would have reported an unresolved start if that descent had exceeded 3,000 shortcut steps.

| m | Starts | H center | C center | Hit by H center | Hit by C center | Hit by 5m H steps | Hit by 8m C steps |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 8 | 256 | 38 | 57 | 186 | 186 | 186 | 186 |
| 10 | 1,024 | 48 | 72 | 686 | 685 | 690 | 697 |
| 12 | 4,096 | 57 | 86 | 2,544 | 2,537 | 2,619 | 2,702 |
| 14 | 16,384 | 67 | 101 | 10,023 | 9,983 | 10,428 | 10,843 |
| 16 | 65,536 | 77 | 115 | 40,246 | 39,760 | 41,788 | 44,062 |
| 18 | 262,144 | 86 | 130 | 159,238 | 158,782 | 167,953 | 180,080 |
| 20 | 1,048,576 | 96 | 144 | 641,823 | 636,647 | 675,237 | 727,098 |

These finite samples check the two step conventions. They supply no asymptotic error bound. In particular, the exact central ordinary frequency at $m=20$ exceeds one half even though its limiting value is at most one half.

**Proof status.** The new deductions above have not been formalized. The most direct next Lean target is the implication from the uniform rate and legal-word realization to (3) for a nonperiodic predecessor of any ternary unit. Applied to the bad set, it already gives the density-one equivalence without the time-distribution argument.

[Positive-density evidence](Positive-natural-density.md) · [Quantitative passes](Quantitative-density-update.md) · [Earlier package review](Collatz-endpoints.md)
