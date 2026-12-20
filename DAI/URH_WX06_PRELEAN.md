# WX-06 / WX-I06 · A single finite prime-power test for the Grand bound

**Pre-Lean paper theorem.** For the [WX-04 readings](URH_WX04_PRELEAN.md#1-object-and-readings), a single sequence of finite arithmetic expressions converges to the number of off-axis zeros, including multiplicities. The limit can be infinite. Reflection separates the two outcomes relevant to WX-06. Zero gives the exact sparse bound, while even one off-axis pair forces a limit of at least two.

The [selected Grand task](URH_WX_TASKS/WX-06_Grand_Sparse_Bound.txt) remains open. The new test still needs an independent arithmetic upper bound and the selected identification. The [Lean source guide](URH_WX06_PRELEAN_PREFIX.txt) covers the conditional implications, image transfer and energy reductions. The growing-cutoff estimates in §§2–4 below are paper results.

**[Fixed-disk test and conditional URH equivalence](#7-a-fixed-disk-equivalence-from-the-local-euler-identity).** The second PreLean pass uses a separate cutoff sequence for each disk. It needs only the local Euler match for the Grand line criterion. Section 8 states the additional coverage and signed-order hypotheses for selected URH.

**[Two scalar prime sums and the Grand image](URH_WX06_PROBES_PRELEAN.md).** Pass 3 uses integer increments of the centered prime sum. The two moving-width readings and a center identity suffice for the residual energy estimate. The guide separates the source-level argument from the continuous sampling estimates.

## 1. Statement

Fix one object satisfying [WX-04 §1](URH_WX04_PRELEAN.md#1-object-and-readings). Write $c=5/2$, $B_j=c+2j$, $\sigma_j=3+2j$ and $H(z)=\Lambda(1/2+z)/\Lambda(3)$. Thus $H(c)=1$, its zeros lie in $|\Re z|\le1/2$, reflection preserves their multiplicities, and its growth exponent satisfies $1\le\theta<2$. The Euler logarithm coefficients obey $\sum_{n\ge2}|\ell_n|n^{-5/2}<\infty$. Keep the completion factor $G$ of WX-04, including the conductor term.

For each integer $X\ge3$ use natural logarithms and set

$$
d=\lfloor\sqrt{\log X}\rfloor,\quad T=\sqrt d,\quad
j=\lfloor\log d\rfloor,\quad B=B_j,\quad \sigma=\sigma_j.
$$

Use exactly the degree-at-most-$d$ polynomial $P_X$ of WX-04. It is the Taylor truncation in $w=z-c$ of

$$
\frac{G(3+w)}{G(3)}
\exp\left(\sum_{2\le n\le X}\ell_n n^{-3}(e^{-w\log n}-1)\right).
$$

Write $\eta(v)=\max(0,\min(1,2-|v|))$. Count each polynomial root with multiplicity. Define the finite quantities

$$
\begin{aligned}
R_X^*&=\Re\left(\frac{G'(\sigma)}{G(\sigma)}
    -\sum_{2\le n\le X}\ell_n(\log n)n^{-\sigma}\right),\\
A_X^*&=\sum_{P_X(\zeta)=0}\eta(d\,\Re\zeta)
             \frac B{B^2+(\Im\zeta)^2},\\
D_X^*&=B(R_X^*-A_X^*),\\
K_X&=\#\{\zeta:P_X(\zeta)=0,\ |\zeta|\le T,\ |\Re\zeta|>1/d\}.
\end{aligned}
$$

The inputs are finite prime data and completion-factor evaluations. $K_X$ uses only the polynomial. No zero of the continued function occurs in either test. A finite expression here can involve exact complex numbers. No numerical root-separation guarantee is assumed.

**Theorem.** Let $N$ be the total number of zeros of $H$ off the imaginary axis, with multiplicity. For the actual readings $R_j,A_j$ of WX-04,

$$
\lim_{j\to\infty} B_j(R_j-A_j)
=\lim_{X\to\infty}D_X^*
=\lim_{X\to\infty}K_X=N\in 2\mathbb N\cup\{+\infty\}.
\tag{1}
$$

In particular each of the following is equivalent to the others for this object.

* For every $J$ some $j\ge J$ has $B_j(R_j-A_j)\le1$.
* For every $X_0$ some $X\ge\max(X_0,3)$ has $D_X^*\le1$.
* For arbitrarily large $X$, $K_X\le1$.
* All the marks satisfy $\Re s=1/2$.

The second test can use any fixed threshold strictly between zero and two. Equivalently $\liminf_X D_X^*<2$ suffices. The count is eventually zero in the successful case. These conclusions use the reflected completion in WX-04. An arbitrary AxisReadout supplies a weaker one-atom obstruction.

## 2. Localization on a growing disk

The fixed-test limits alone would not justify letting $j$ grow with $X$. We first bound the displacement of polynomial roots on the entire disk $|z|\le T$.

**Approximation.** For some $\kappa>0$ depending at most on the object, eventually

$$
\max_{|z|\le T+1}|P_X(z)-H(z)|\le e^{-\kappa d}.
\tag{2}
$$

Put $L=T+1+c$. By [WX-04 (2)](URH_WX04_PRELEAN.md#3-two-estimates-for-the-finite-polynomials), the perturbation of the exact degree-$d$ Taylor sum on $|z-c|\le L$ is bounded by $C X^{-1/4}(d+1)(L/r)^d$ for a fixed $r>0$. Its logarithm is at most $-d^2/4+O(d\log d)$. Cauchy's estimate on the disk of radius $2L$ about $c$ bounds the Taylor tail by $2^{-d}\exp(O(L^\theta))$. Since $L^\theta=o(d)$, (2) follows. Applying Cauchy's derivative estimate on unit circles gives the same exponential accuracy for first derivatives on $|z|\le T$.

**Lower bound away from zeros.** On $|z|\le T$ at distance at least $1/d$ from every zero of $H$,

$$
|H(z)|\ge\exp(-O(T^\theta\log(2d)))=\exp(-o(d)).
\tag{3}
$$

Choose $4L<R<5L$ with no zero on $|z-c|=R$. For each zero $c+a$ inside this disk, repeated with its multiplicity, use the factor

$$
b_a(w)=\frac{R(w-a)}{R^2-\bar a w}.
$$

It has modulus one on the boundary and $0<|b_a(0)|<1$. The quotient $F(w)=H(c+w)/\prod_a b_a(w)$ is holomorphic and zero-free on the closed disk after cancellation. Thus $|F(0)|\ge1$ and $\log|F|\le M=C'(1+R)^\theta$ by the maximum principle. For $|w|\le R/2$ the Poisson kernel is at most three times its value at zero. Apply it to the nonnegative harmonic function $M-\log|F|$ to get $\log|F(w)|\ge-2M$.

At the points in (3) every factor has modulus at least $1/(2Rd)$. By [WX-04 (3)](URH_WX04_PRELEAN.md#3-two-estimates-for-the-finite-polynomials) the count of factors is $O(R^\theta)$. Multiplication gives (3) because $d^{\theta/2}\log(2d)=o(d)$.

It follows from (2) and (3) that **every** root of $P_X$ in $|z|\le T$ is within $1/d$ of a zero of $H$ for all sufficiently large $X$. In particular $|\Re\zeta|\le1/2+1/d$ there. No lower bound on spacing or on derivatives at moving zeros has been used.

## 3. Counting and the exact reading

Fix any finite set of distinct off-axis zeros of $H$. Surround them by disjoint fixed disks with zero-free boundaries, away from the axis, containing no other zeros. Rouché's theorem and (2) recover each multiplicity in these disks for large $X$. All these roots contribute to $K_X$. If $N$ is infinite this proves $K_X\to+\infty$.

If $N$ is finite, take all the off-axis zeros in this argument. Any root counted by $K_X$ lies within $1/d$ of an off-axis zero by §2, since its distance to the axis exceeds $1/d$. Thus all counted roots are in the chosen disks eventually, and $K_X=N$ eventually. This also handles $N=0$.

For the exact reading, [WX-04 (8)](URH_WX04_PRELEAN.md#5-the-full-reading-and-the-six-fields) expresses $B_j(R_j-A_j)$ as a sum over the off-axis zeros $x+iy$ of

$$
\frac{B_j(B_j-x)}{(B_j-x)^2+y^2}.
$$

Each term is positive and tends to one. For finite $N$ pass through the finite sum. For infinite $N$ retain any finite subcollection for a lower bound. Reflection $z\mapsto-\bar z$ has no fixed point off the axis and preserves orders. This proves the claimed alternatives for $N$ and the first and last limits of (1).

## 4. The finite signed comparison

The Euler tail gives $|R_X^*-R_j|=O(X^{-1/4})$ uniformly in $j$, using $\sigma\ge3$ and boundedness of $(\log n)n^{-1/4}$. Here $B=O(1+\log d)$, so the scaled error tends to zero.

Both $\pm B$ are eventually in $|z|\le T$ and stay at distance at least two from every zero of $H$. At these points (2) and (3) bound the error in replacing $H'/H$ by $P_X'/P_X$ by $\exp(-\kappa d+o(d))$. Indeed the two denominators have modulus at least $\exp(-o(d))$ up to a constant and $|H'|\le\exp(O(L^\theta))$ by Cauchy's estimate. This remains negligible after multiplication by $B$. Reflection gives $(H'/H)(-B)=-\overline{(H'/H)(B)}$. Subtracting the two polynomial logarithmic derivatives as in [WX-04 (7)](URH_WX04_PRELEAN.md#5-the-full-reading-and-the-six-fields) now gives

$$
D_X^*=\sum_{P_X(\zeta)=0}
\left(q_B(\zeta)-\eta(d\,\Re\zeta)q_B(i\Im\zeta)\right)+o(1),
\qquad q_B(z)=\Re\frac{B^2}{B^2-z^2}.
\tag{4}
$$

For $|\zeta|>T$ we have $T>2B$ eventually and $|q_B(\zeta)|\le2B^2/|\zeta|^2$. Whenever the window is nonzero, $|\Re\zeta|\le2/d$ implies $(\Im\zeta)^2\ge|\zeta|^2/2$ on this tail. By the uniform square-tail estimate of WX-04 the entire discarded part is $O(B^2T^{\theta-2})=o(1)$.

Inside the disk $|\Re\zeta|\le1$ eventually by §2, so $q_B(\zeta)\ge0$. For $|x|\le2/d$,

$$
|q_B(x+iy)-q_B(iy)|\ll x^2/B^2
$$

uniformly in $y$. Indeed $q_B(x+iy)$ is the average of $B(B\pm x)/((B\pm x)^2+y^2)$ over both signs. The second derivative in $x$ of each summand has modulus at most $2B/(B-|x|)^3$ by the reciprocal formula. The first-order terms cancel. With at most $d$ roots the total replacement error is $O(1/(dB^2))$. Consequently (4) becomes

$$
D_X^*=\sum_{\substack{P_X(\zeta)=0\\|\zeta|\le T}}
      (1-\eta(d\,\Re\zeta))q_B(\zeta)+o(1).
\tag{5}
$$

All displayed summands are nonnegative. Every fixed off-axis disk in §3 contributes its multiplicity in the limit since $q_B\to1$ uniformly on bounded sets. If $N$ is finite, every nonzero summand eventually lies in one of those disks by localization. If $N$ is infinite, use arbitrarily many fixed disks for the lower bound. This proves the remaining limit and all equivalences of §1. In the infinite case no subtraction of two infinite limits is involved.

For finite $N$ the same argument gives $D_X^*=N+O(B^{-2})$. On the fixed disks the summands are $1+O(B^{-2})$ and the discarded errors decay faster than any fixed power of $1/B$ since $T=\sqrt d$ and $\theta<2$. When $N=0$ the sum in (5) vanishes eventually, leaving only those smaller errors.

## 5. From a finite estimate to the active arithmetic image

Fix an actual model $S$, an encoding $g\mapsto d$, and its continuation package $P$. Write $\phi(w)=3+5w/(1-w)$, and let $F_d$ be the holomorphic pole-regularized Cayley continuation of the model on the unit disk. Assume the following matches for each object on which this route is used.

1. The selected marks are the WX-04 marks. Each right-hand mark $s$ satisfies $\Re s<1$, and the model pole factor at $s$ is nonzero.
2. There is a holomorphic nowhere-zero function $U$ on the disk with the local identity near $w=0$

$$
\mathrm{cayleyRegularized}(S,d,w)=U(w)H(\phi(w)-1/2).
\tag{6}
$$

This is an extra normalization check. The pole-cleared completion, its archimedean factors and the model's regularization must actually give (6). A quotient with an uncancelled pole or zero inside the disk does not qualify.

**Transfer.** By the center germ of $P$ and uniqueness on the disk, (6) holds with $F_d$ on the left throughout the disk. For a right-hand mark $s$, the inverse coordinate $w=(s-3)/(s+2)$ has modulus less than one. At that point $F_d(w)=0$. Strip agreement and the nonzero pole factor give $S.\mathrm{standardL}(d,s)=0$. This supplies the same-point Grand transfer into the range of the encoding. [DiskMatch](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXI06Transfer.lean#L28-L56) needs only the zero reading and germ for this direction.

**Energy.** Under these matches the finite test of §1 is equivalent to the radius bounds for this model index. Indeed if the test succeeds then $H$ has only zeros on the axis. Because $\Re\phi(w)>1/2$ on the disk and $U$ is nowhere zero, $F_d$ has no disk zero. Thus $F_d'/F_d$ is holomorphic there. For each $b>1$, Cauchy's estimate on the circle of radius $1/b$ gives

$$
|[w^k]\,(F_d'/F_d)|\le \max_{|w|=1/b}|F_d'(w)/F_d(w)|\, b^k.
$$

These coefficients equal the model Taylor coefficients by [continuation_taylor_eq](../langlands-assembly/LanglandsAssembly/GrandRHPoleRegularization.lean). The exponential tail supplied by $P$ gives a bounded difference to the finite prime–Laguerre coefficients. Hence those coefficients have subexponential growth and satisfy the [radius bounds](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXImage.lean#L54-L82).

Conversely the bounds imply subexponential Taylor growth. The model's Taylor obstruction excludes any transferred right zero. Reflection from WX-04 excludes the left marks as well. This gives the finite test by (1). The converse uses the transfer and reflection. The equivalence is specific to these matches.

For the active [WX-I06](https://github.com/randogelist/attack-on-stokes/blob/7a248894a0f8f9510a6cdbe0f7adc6efd41dff05/DAI/URH_CONDITIONAL_CLOSURE_B-TIER.txt#L4824-L4835) apply the energy direction only on the part of the range where the conjunction of RegularRight and AfterRemoval fails. The [range constructor](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXI06Grand.lean#L43-L70) then supplies the package. Every transferred right zero already witnesses failure of that conjunction, by the strip condition and AfterRemoval.right. Reflection is a separate input for the line conclusion.

## 6. What remains to prove

* **Retained WX-06.** Use the exact identifications in [WX-04 §6](URH_WX04_PRELEAN.md#6-return-to-the-selected-family). On each remaining selected object prove $D_X^*\le1$ or $K_X\le1$ for arbitrarily large cutoffs by an independent arithmetic argument. The resulting zero count is zero, so the exact gap vanishes at every anchor. The same $b_G,f_G,a_G$ satisfy $h_6$. The successful cutoffs can depend on the object.
* **Active WX-I06.** Construct the actual model, continuation and transfer. Under (6) the same test supplies the residual energy bounds. Alternatively use [the representative reduction](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXI06Transfer.lean#L71-L92) to transport bounds between indices with equal regularized germs. That reduction needs the two tail estimates and equality of germs. It does not cover an arbitrary multiplier.
* **Selected prime statistic.** The finite expressions here use $P_X$ itself. Agreement of another statistic with the WX-04 limits at fixed $j,N$ does not imply agreement along $j=\lfloor\log d\rfloor$. For a replacement $\widetilde A_X$ in the moving test, a sufficient check is $B|\widetilde A_X-A_X^*|\to0$. The exact ordered limits in the original readout remain a separate matter.

For a consistency check the off-axis example in [WX-04 §7](URH_WX04_PRELEAN.md#7-check-with-off-axis-and-multiple-zeros) has infinitely many reflected pairs. Both finite tests diverge by (1). Adding a double central zero changes the two exact readings by the same $2/B_j$, so the limiting count is unchanged. This illustrates why readout construction alone cannot prove the required inequality.

## 7. A fixed-disk equivalence from the local Euler identity

**Second PreLean pass.** The new source starts from [WX-04's LocalEuler](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandEuler.lean) and [Completion](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandDivisor.lean). A local Euler identity and summability of the weighted coefficients suffice here. The proof uses the actual polynomial of §1, including its normalization at $5/2$. Computing a full trace or pairing roots with all their multiplicities is unnecessary for this test.

For $M\in\mathbb N$, count polynomial roots with their multiplicities by

$$
K(M,X)=\#\{\zeta:P_X(\zeta)=0,\ |\zeta|\le M,\ d(X)|\Re\zeta|>1\}.
$$

The [WindowTest](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX06Count.lean#L19-L33) for one object is

$$
\forall M\in\mathbb N,\quad\forall X_0\in\mathbb N,\quad
\exists X\ge X_0,\qquad K(M,X)\le1.
\tag{7}
$$

The disk is fixed before requesting arbitrarily late cutoffs. The original moving test $K_X\le1$ at arbitrarily large $X$ implies (7) by inclusion, since $\sqrt{d(X)}\to\infty$. The same implication holds for **any** radius tending to infinity.

**Claim.** Under the stated completion and Euler match, (7) is equivalent to the line law for this object. If (7) holds, then for every fixed $M$, eventually $K(M,X)=0$. This last assertion gives no uniform rate as $M$ grows.

**From the count to the line.** The WX-04 estimates give local uniform convergence. Around a zero $z$ of $H$, take a sufficiently small circle on which $|H|$ has positive minimum. Eventually $|P_X(z)|$ is strictly less than the minimum of $|P_X|$ on that circle. If $P_X$ had no root in the closed disk, the maximum principle applied to $1/P_X$ would contradict this strict inequality. This proves [persistence](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX06Persistence.lean#L69) in every fixed neighborhood, including for a multiple zero.

An off-axis zero gives a reflected pair $z,-\bar z$ with $\Re z>0$ after interchanging them if necessary. Use neighborhoods of radius less than $\Re z/2$. One fixed integer disk contains both neighborhoods. For every sufficiently large cutoff there is a polynomial root in each, with real parts of opposite signs and magnitude greater than $\Re z/2$. Both are then counted, contradicting (7). Only the implication from marks to completion zeros is needed for this direction.

**From the line to the count.** The exact mark correspondence puts every completion zero on the axis. Fix a disk about $c=5/2$ of radius $R>0$ and an integer $m\ge0$. At every root $w$ of $P_X$ in that disk the WX-04 germ estimate and Taylor remainder give

$$
d^m |H(w)|\ \le\ d^m \big((d+1)C+B_R\big)2^{-d}\ \longrightarrow\ 0.
\tag{8}
$$

Here $B_R$ bounds the shifted completion on the circle of radius $2R$. The estimate is uniform over these roots. For each point $z$ take the local factorization $H(w)=(w-z)^m g(w)$ with $m$ its finite order and $g(z)\ne0$. Shrink the neighborhood so $|g(w)|>|g(z)|/2$. At any polynomial root there, (8) eventually forces $(d|w-z|)^m<1$. If $m=0$ this excludes every such root. Otherwise $\Re z=0$, so $d|\Re w|<1$. Compactness combines these neighborhoods over the disk of radius $M$ about zero. This proves [eventual zero count and the equivalence](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX06Euler.lean#L96-L145).

This argument also works with the quantitative local germ estimate itself. It avoids a growth bound on the entire completion and any labeling of polynomial roots. The exact numerical limits for the prescribed growing disk and signed statistic in (1) still use §§2–4.

## 8. Conditional application to selected URH

The [selected split](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX06Euler.lean#L156-L194) keeps the three downward providers and one matched completion and local Euler expansion for each selected Grand object. Under these assumptions selected URH is equivalent to (7) for every Grand object **and** the motivic line law.

The [signed-order route](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX06Orders.lean#L20-L48) assumes an actual [WX-05 OrderCase](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX05Orders.lean) for each selected motive. Nonzero signed order at a detected mark gives a literal Dedekind zero and hence a Grand mark at the same point. With right-only detection, use the same motive's reflection to reduce to a right mark. With detection on both sides, the Grand line law already excludes every off-line mark. Under these additional assumptions selected URH is equivalent to the Grand tests (7) alone.

The [disk-energy proof](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX06DiskEnergy.lean) and [analytic unit proof](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX06Unit.lean) give the model version of (7) with the actual continuation and normalization of §5. For [positive products](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX06Products.lean), absence of disk zeros is equivalent to absence for each factor. This supplies the energy equivalence without calculating the numerical rates of BX-23.

The separate [finite check target](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX06FiniteCheck.lean) passed the [Worker 1 check](URH_WX_NATIVE.md) via `URHWXPreleanCheck` at `46b0812e33`. Earlier native receipts cover different targets. No selected Euler match, signed-order realization, or independent bound in (7) is supplied here. The interval sums in revision 6, equation (46.1), are a separate route to the energy field.
