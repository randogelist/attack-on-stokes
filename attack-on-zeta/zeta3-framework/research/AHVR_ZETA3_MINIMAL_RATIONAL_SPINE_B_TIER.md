# AHVR setup for a smaller zeta(3) irrationality proof

Date: 2026-12-06

Status: B-Tier mathematical derivation and proposed formal organization. The standing AHVRPNT_UNCONDITIONAL statement is used as a supplied hypothesis. A separate, stronger route is described from the full ArithmeticHilbertVectorResolvent input. No Lean compilation, kernel audit, or final certification is asserted here.

## 1. Recommended endpoint and architecture

The irrationality consumer should request only this integer-valued denominator contract:

\[
\boxed{\forall N\in\mathbb N\;\exists n\ge N:\quad d_n^3<21^n,}
\qquad d_n=\operatorname{lcm}(1,\ldots,n),\quad d_0=1.
\tag{D21}
\]

Proposed descriptive name: `AHVR_LCM_COFINAL_21`. This is a specification, not an existing checked declaration under that name.

For the largest concrete reduction of the recovered integral proof, combine D21 with a rational-function construction:

\[
R_n(t)=\left(\frac{\prod_{j=1}^n(t-j)}{\prod_{j=0}^n(t+j)}\right)^2,
\qquad F_n=-\sum_{m=1}^{\infty}R_n'(m).
\]

One partial-fraction calculation and one rational telescoping identity give

\[
F_n=2A_n\zeta(3)-V_n,
\quad A_n\in\mathbb Z,
\quad d_n^3V_n\in\mathbb Z,
\]

and the elementary argument below proves

\[
0<F_n\le\frac{25^6}{52}\,25^{-n}\qquad(n\ge5).
\]

At arbitrarily large good indices supplied by D21,

\[
\boxed{0<d_n^3F_n\le\frac{25^6}{52}\left(\frac{21}{25}\right)^n.}
\]

These are arbitrarily small positive integer linear forms in zeta(3). The archived `IRRATIONAL_OF_INTEGER_LINEAR_FORMS` criterion already accepts exactly that conclusion; no new final irrationality criterion is necessary.

This organization removes the shifted Legendre polynomials, Rodrigues formula, double and triple integrals, repeated integration by parts, multivariable kernel optimization, and exact recurrence asymptotics. The rational-function replacement is a change to the zeta(3) construction, while AHVR supplies its denominator-growth input.

## 2. Two valid AHVR providers for the same denominator contract

### 2.1 From the full AHVR resolvent: expose the raw principal-character estimate

The inspected AHVR source at commit `03d04eadf1a3f54943ee2020a54492f552deaab7` contains

`rawCharacterEstimate_of_importedFormula (hAHVR : ArithmeticHilbertVectorResolvent) chi hp : RawCharacterEstimate chi`.

The definition of `RawCharacterEstimate` is an estimate on the actual finite twisted von Mangoldt sum. For the primitive principal character of conductor one it specializes to

\[
|\psi(x)-x|\le C(L+\log x)^2\sqrt{x}\qquad(x>1),
\tag{R}
\]

for fixed nonnegative constants C,L, where

\[
\psi(x)=\sum_{m\le x}\Lambda(m).
\]

Use the exact elementary identity

\[
\log d_n=\sum_{p^a\le n}\log p=\psi(n).
\tag{LCM}
\]

Because

\[
C(L+\log n)^2/\sqrt n\longrightarrow0,
\]

(R) gives \(\psi(n)<cn\) for all sufficiently large n whenever c>1. Choose

\[
c=\frac{\log21}{3}>1,
\]

using the elementary inequality e^3<21. Exponentiating gives an eventual all-index version of D21, and hence D21 itself.

This is the shortest route if the full AHVR resolvent is a supplied input. It avoids compact tests, Fourier/cosine calculations, completion-correction integrals, and partial summation in the downstream adapter.

The inspected proof of the raw estimate invokes the GRH consequence of the full resolvent and a truncated explicit formula. Thus this route does not derive ordinary PNT as an intermediate theorem, but it does use a strong prime-power error estimate. It is not a deduction from the weaker compact-test AHVRPNT convergence statement alone.

### 2.2 From AHVRPNT_UNCONDITIONAL alone: one fixed quadratic test

The premise-free compact-test convergence statement is a standing supplied hypothesis for this discussion. Its test is fixed once and for all:

\[
f(t)=
\begin{cases}(1-|t|)^2,& |t|\le1,\\0,&|t|>1.\end{cases}
\]

This belongs to C_c(R,R). Define the angular-frequency cosine transform

\[
h(v)=\int_{\mathbb R}f(t)\cos(tv)\,dt.
\]

Two integrations by parts give

\[
h(v)=\frac{4(v-\sin v)}{v^3}\quad(v\ne0),
\qquad h(0)=\frac23.
\tag{K}
\]

The transform is positive and decreasing on [0,infinity). To verify monotonicity, set

\[
G(v)=v(2+\cos v)-3\sin v.
\]

Then h'(v)=-4G(v)/v^4 for v>0. On [0,pi],

\[
G(0)=G'(0)=G''(0)=0,
\qquad G'''(v)=v\sin v\ge0,
\]

so G>=0. For v>=pi>3,

\[
G(v)\ge v-3>0.
\]

Positivity follows from sin(v)<v for v>0. Also

\[
0<h(v)\le\frac23\quad(v\ge0),
\qquad h(v)\ge\frac2{v^2}\quad(v\ge2).
\tag{Kbounds}
\]

For a proof avoiding the global monotonicity calculation, it is sufficient to use the elementary estimate h'(v)<=4(3-v)/v^4<=0 for v>=3 and absorb the fixed initial segment in a uniform constant.

Write

\[
\sigma_X=\frac12+\frac1{\sqrt{\log X}},
\qquad w_X(u)=u^{-\sigma_X}h(\log u),
\]

\[
W_X=\int_1^Xw_X(u)\,du,
\qquad E_X=\sum_{m\le X}\Lambda(m)w_X(m)-W_X.
\]

The inspected AHVR normalization gives exactly

\[
E_X=\int f(t)\Re C(\sigma_X+it)\,dt-\pi\,\mathcal P_X(f),
\]

where

\[
C(s)=s^{-1}-\frac{\log\pi}{2}+\frac12\operatorname{digamma}(s/2).
\]

The completion integral is bounded on the fixed compact rectangle 1/2<=Re(s)<=3/4, |Im(s)|<=1, and the AHVR prime statistic converges by the supplied input. Therefore E_X is eventually bounded above.

The consumer of this particular AHVR test needs only the smaller condition

\[
\boxed{\exists B\in\mathbb R\;\forall N\;\exists X\ge N:\quad E_X\le B.}
\tag{A}
\]

No zero-counting value, convergence rate, changing test, or all-character information is required by (A).

Each w_X is positive and decreasing, and w_X<=2/3. Its mass diverges. Once sigma_X<=3/4 and X/2>=e^2,

\[
W_X\ge\int_{X/2}^{X}\frac{2u^{-3/4}}{\log^2u}\,du
\ge\frac{X^{1/4}}{\log^2X}\longrightarrow\infty.
\tag{Mass}
\]

Fix c>1. If psi(k)>=ck for every k>=N>=1, discrete partial summation gives

\[
\begin{aligned}
\sum_{m\le X}\Lambda(m)w_X(m)
&=\psi(X)w_X(X)+\sum_{k=1}^{X-1}\psi(k)(w_X(k)-w_X(k+1))\\
&\ge c\left[Nw_X(N)+\sum_{k=N+1}^{X}w_X(k)\right]\\
&\ge cW_X-cN.
\end{aligned}
\]

Consequently

\[
E_X\ge(c-1)W_X-cN\longrightarrow+\infty,
\]

contradicting (A). Hence one fixed quadratic test gives

\[
\boxed{\forall c>1\;\forall N\;\exists n\ge N:\quad \psi(n)<cn.}
\tag{Cofinal}
\]

Taking c=log(21)/3 and using (LCM) proves D21 directly. No ordinary-PNT conclusion is used as an intermediate result. This improves the earlier f_5 autocorrelation adapter: there is no m/M comparison, no special 25/24 exponent, and no loss in the leading LCM exponent.

A finite version is also available: for X>=N>=1, if

\[
E_X<(c-1)W_X-cN,
\]

then there is n in [N,X] with psi(n)<cn. Otherwise the same finite partial-summation inequality contradicts the displayed strict inequality.

## 3. Rational function and exact cubic denominator arithmetic

For n>=0 let

\[
q_n(t)=\frac{\prod_{j=1}^n(t-j)}{\prod_{j=0}^n(t+j)},
\qquad R_n(t)=q_n(t)^2,
\qquad F_n=-\sum_{m=1}^{\infty}R_n'(m).
\]

Set

\[
c_{n,k}=(-1)^{n-k}\binom nk\binom{n+k}{k}\qquad(0\le k\le n).
\]

The elementary partial-fraction identity is

\[
q_n(t)=\sum_{k=0}^n\frac{c_{n,k}}{t+k}.
\tag{PF1}
\]

It can be verified by multiplying by the common denominator and evaluating at its n+1 distinct roots. The coefficients are integers.

Squaring PF1 and using

\[
\frac1{(t+k)(t+\ell)}=\frac1{\ell-k}
\left(\frac1{t+k}-\frac1{t+\ell}\right)
\qquad(k\ne\ell)
\]

gives

\[
R_n(t)=\sum_{k=0}^n\left(\frac{a_{n,k}}{(t+k)^2}+\frac{b_{n,k}}{t+k}\right),
\]

where

\[
a_{n,k}=c_{n,k}^2,\qquad
b_{n,k}=2c_{n,k}\sum_{\ell\ne k}\frac{c_{n,\ell}}{\ell-k}.
\]

All indices in the sum range from 0 to n. Since 1<=|ell-k|<=n,

\[
d_n b_{n,k}\in\mathbb Z.
\]

Pairwise cancellation gives

\[
\sum_{k=0}^n b_{n,k}=0.
\]

Define

\[
A_n=\sum_{k=0}^n a_{n,k}
=\sum_{k=0}^n\binom nk^2\binom{n+k}{k}^2\in\mathbb Z_{>0},
\]

and H_k^(s)=sum_{j=1}^k j^(-s). Differentiating the finite partial fractions and summing the absolutely convergent tails gives

\[
F_n=2A_n\zeta(3)-V_n,
\qquad
V_n=\sum_{k=0}^n\left(2a_{n,k}H_k^{(3)}+b_{n,k}H_k^{(2)}\right).
\tag{Form}
\]

The zeta(2) coefficient cancels because the b coefficients sum to zero. Since

\[
d_n^3H_k^{(3)}\in\mathbb Z,\qquad d_n^2H_k^{(2)}\in\mathbb Z,
\]

we obtain

\[
\boxed{A_n\in\mathbb Z,\qquad d_n^3V_n\in\mathbb Z.}
\tag{Arithmetic}
\]

There is no d_(2n) denominator cost. No residue theorem or complex integration is needed for this calculation.

## 4. One explicit rational identity gives both recurrences

Write

\[
\beta_n=(2n+1)(17n^2+17n+5),
\]

\[
s_n(t)=4(2n+1)(-2t^2+t+(2n+1)^2),
\qquad S_n(t)=s_n(t)R_n(t).
\]

The rational certificate, recorded in Zudilin's elementary-proof paper, is

\[
\boxed{(n+1)^3R_{n+1}(t)-\beta_nR_n(t)+n^3R_{n-1}(t)
=S_n(t+1)-S_n(t)}
\tag{Tel}
\]

for n>=1. To verify it, use the three product ratios

\[
\frac{R_{n+1}(t)}{R_n(t)}=\frac{(t-n-1)^2}{(t+n+1)^2},
\quad
\frac{R_{n-1}(t)}{R_n(t)}=\frac{(t+n)^2}{(t-n)^2},
\]

\[
\frac{R_n(t+1)}{R_n(t)}=
\frac{t^4}{(t-n)^2(t+n+1)^2}.
\]

After clearing denominators the required statement is a polynomial identity. One needs to check this fixed certificate, not implement a certificate-discovery algorithm. A symbolic algebra check of this identity in the present investigation returned exact residual zero; this is not a Lean proof check.

### 4.1 The recurrence for F

Differentiate Tel and sum at t=1,...,M. The right side telescopes to S_n'(M+1)-S_n'(1). For n>=1, R_n has a double zero at 1, so S_n'(1)=0. Also S_n'(M+1)->0, since S_n is a rational function with a finite limit at infinity. Passing to the limit gives

\[
\boxed{(n+1)^3F_{n+1}-\beta_nF_n+n^3F_{n-1}=0\qquad(n\ge1).}
\tag{RecF}
\]

The restriction n>=1 matters. The n=0 boundary term is nonzero and is already represented by the initial values below.

### 4.2 The recurrence for A, without assuming irrationality

It would be circular to compare the coefficients of zeta(3) in Form using rational independence. Instead, compare double-pole coefficients in the rational identity Tel.

Extend a_(n,k) by zero outside 0<=k<=n. The coefficient of (t+k)^(-2) in Tel satisfies

\[
\begin{aligned}
&(n+1)^3a_{n+1,k}-\beta_na_{n,k}+n^3a_{n-1,k}\\
&\quad=s_n(1-k)a_{n,k-1}-s_n(-k)a_{n,k}.
\end{aligned}
\]

Summing over the finite union of pole locations cancels the right side. Therefore

\[
\boxed{(n+1)^3A_{n+1}-\beta_nA_n+n^3A_{n-1}=0\qquad(n\ge1).}
\tag{RecA}
\]

This is finite rational algebra: the sum of all double-pole coefficients is unchanged by translation t->t+1, and polynomial parts contribute nothing.

This operation is not the coefficient of t^(-2) in the expansion at infinity: simple-pole terms can also contribute to that coefficient. The finite sum of the actual double-pole coefficients is the operation used here.

The initial values are

\[
A_0=1,\quad A_1=5,\qquad F_0=2\zeta(3),\quad F_1=10\zeta(3)-12.
\tag{Initial}
\]

## 5. A coarse bound replaces delicate asymptotic analysis

For integers 1<=m<=n, R_n'(m)=0 because the numerator has a double zero there.

For m>n,

\[
0<R_n(m)=\frac1{m^2}\prod_{j=1}^n
\left(\frac{m-j}{m+j}\right)^2\le\frac1{m^2}.
\]

The logarithmic derivative is

\[
\frac{R_n'(m)}{R_n(m)}=-\frac2m+
2\sum_{j=1}^n\left(\frac1{m-j}-\frac1{m+j}\right).
\]

Each term in parentheses lies in [0,1], so

\[
|R_n'(m)|\le\frac{2n+2}{m^2}.
\]

Using the elementary telescoping estimate

\[
\sum_{m=n+1}^\infty\frac1{m^2}
\le\sum_{m=n+1}^\infty\frac1{m(m-1)}=\frac1n,
\]

we get

\[
\boxed{|F_n|\le4\qquad(n\ge1).}
\tag{Bound4}
\]

This also establishes absolute convergence of the defining series for n>=1; n=0 is the convergent 2*zeta(3) series.

## 6. A crude growth inequality is sufficient

The initial values and RecA show inductively that A_n>=A_(n-1)>0. Indeed,

\[
\beta_n-n^3-(n+1)^3=4(2n+1)^3>0.
\]

For n>=5,

\[
\beta_n-n^3-25(n+1)^3
=8n^3-24n^2-48n-20>0.
\]

Writing n=j+5 makes this positivity immediate:

\[
8j^3+96j^2+312j+140>0.
\]

Consequently

\[
\boxed{A_{n+1}\ge25A_n\quad(n\ge5),\qquad A_n\ge25^{n-5}\quad(n\ge5).}
\tag{Growth25}
\]

Together with Bound4, this proves F_n/A_n->0. No exact characteristic root or asymptotic expansion is needed.

## 7. A determinant identity gives positivity and smallness together

Let

\[
\mathcal W_n=A_nF_{n-1}-A_{n-1}F_n\qquad(n\ge1).
\]

The common recurrence and Initial give

\[
\mathcal W_{n+1}=\frac{n^3}{(n+1)^3}\mathcal W_n,
\qquad\mathcal W_1=12.
\]

Hence

\[
\mathcal W_n=\frac{12}{n^3},
\qquad
\frac{F_{n-1}}{A_{n-1}}-\frac{F_n}{A_n}
=\frac{12}{n^3A_nA_{n-1}}>0.
\]

Telescope this identity and use F_N/A_N->0. For every n>=0,

\[
\boxed{\frac{F_n}{A_n}=\sum_{k=n+1}^{\infty}
\frac{12}{k^3A_kA_{k-1}}>0.}
\tag{Tail}
\]

This proves F_n>0 directly. For n>=5, Growth25 and k^(-3)<=1 imply

\[
\begin{aligned}
F_n
&\le\frac{12}{A_n}\sum_{j=1}^{\infty}25^{-(2j-1)}\\
&=\frac{25}{52A_n}\\
&\le\frac{25^6}{52}\,25^{-n}.
\end{aligned}
\tag{Decay25}
\]

The factor 25 is a deliberately sufficient rational bound. Sharp recurrence asymptotics and the classical algebraic decay factor are unnecessary for this proof.

Individual summands -R_n'(m) can have either sign. The positivity conclusion comes from Tail, not from a termwise sign assertion about the original rational-function series.

## 8. Close with the existing integer-linear-form criterion

Define the cleared real form

\[
L_n=d_n^3F_n.
\]

Arithmetic gives

\[
L_n=(2d_n^3A_n)\zeta(3)-d_n^3V_n
\in\mathbb Z\zeta(3)+\mathbb Z.
\]

Tail gives L_n>0 at every index. Combining D21 and Decay25 gives arbitrarily large n with

\[
0<L_n\le\frac{25^6}{52}\left(\frac{21}{25}\right)^n.
\]

Since 21/25<1, for every epsilon>0 some such n has L_n<epsilon. This is precisely the hypothesis of the recovered `IRRATIONAL_OF_INTEGER_LINEAR_FORMS` theorem.

Equivalently, if zeta(3)=a/b with b>0, then bL_n is an integer for every n. Choosing a large good n makes 0<bL_n<1, a contradiction.

The cofinal denominator bound and the decay estimate are used at the same chosen integer n. No intersection of two merely cofinal index sets is asserted: Decay25 holds at every n>=5.

## 9. What cannot be discarded just by strengthening AHVR

For a general family with denominator cost d_n^r and unscaled decay rho^n, the strict leading-exponent budget is

\[
\boxed{e^r\rho<1.}
\]

AHVR can supply cofinal log(d_n)<cn for any c>1, allowing c to be chosen so e^(rc)*rho<1. Stronger prime-error estimates improve lower-order terms; they do not make the leading LCM cost e^(rn) disappear.

A concrete failed shortcut is to use Ball's positive series with only its immediately available fourth-power denominator clearing. Its classical decay rate is rho=(sqrt(2)-1)^4, but

\[
e^4\rho\approx1.6072194752>1.
\]

Thus that fourth-power estimate does not close even at the sharp first-order prime scale. Recovering a cubic denominator or an additional exponential common divisor is essential. The rational-function construction above supplies the cubic denominator directly, without introducing Ball's series.

At the equality boundary e^r*rho=1, subexponential terms may decide the outcome; the strict-budget observation is not an impossibility theorem at that boundary.

AHVR also does not by itself supply the exact identity involving the actual zeta(3), the integrality of its coefficients, or nonvanishing of a selected form. In the proposed spine these are supplied explicitly by partial fractions and the determinant tail identity.

## 10. Formal assembly plan

| Piece | Mathematical endpoint | Status in this investigation |
|---|---|---|
| AHVR provider | D21 | Derived here from either supplied interface; new adapter not compiled |
| Rational partial fractions | Arithmetic and Form | Complete calculation; based on the displayed rational function |
| Rational telescoper | Tel | Published certificate; exact symbolic residual zero checked here |
| Independent sequence recurrences | RecF and RecA | Derived without using irrationality |
| Uniform bound and crude growth | Bound4 and Growth25 | Complete elementary estimates |
| Determinant tail | Positivity and Decay25 | Complete deduction from the previous edges |
| Generic irrationality closure | Arbitrarily small positive integer forms imply irrationality | Present in archived Lean source; no new execution claimed |

Suggested module boundaries are one AHVR denominator adapter, one rational-function arithmetic module, one recurrence-and-tail module, and a short final assembly using the existing criterion. These are organizational suggestions, not claims that new modules have been installed or compiled.

For minimum immediate work on the existing integral proof, keep its three established zeta-specific facts and replace only its denominator branch with D21. That yields cofinal contraction 21/24. For maximum removal of the integral machinery, use the rational spine above, yielding 21/25. Actual Lean line count and compile-time savings require implementation evidence; they cannot be inferred merely from the shorter mathematical interface.

Hiding AHVR behind a small theorem does not automatically erase Lean's transitive imports. A module split and compatible compiled provider imports are needed to realize reuse operationally. No compiler worker was assigned or used in this investigation.

## Sources and evidence

AHVR source pin: `03d04eadf1a3f54943ee2020a54492f552deaab7`.

- [Raw estimate from the full resolvent](https://github.com/randogelist/AHVRPNT/blob/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeTruncatedImport.lean).
- [RawCharacterEstimate definition](https://github.com/randogelist/AHVRPNT/blob/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeBoundary.lean).
- [Prime-power sum and error definitions](https://github.com/randogelist/AHVRPNT/blob/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeMellin.lean).
- [AHVR arithmetic statistic](https://github.com/randogelist/AHVRPNT/blob/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeArithmetic.lean).
- [AHVR endpoint and its published premise](https://github.com/randogelist/AHVRPNT/blob/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPNT.lean).

Rational-function certificate:

- W. Zudilin, [An elementary proof of Apery's theorem](https://www.math.ru.nl/~wzudilin/PS/apery.pdf), 2002, especially the rational function and Lemma 2. The Bound4-to-determinant-tail argument here avoids using the later Ball-series branch of that paper.
- T. Rivoal, [Series hypergeometriques et irrationalite des valeurs de la fonction zeta de Riemann](https://www.numdam.org/article/JTNB_2003__15_1_351_0.pdf), 2003, section 5, for the denominator issue in the Ball construction.
- A. Mahboubi and T. Sibut-Pinote, [A Formal Proof of the Irrationality of zeta(3)](https://arxiv.org/abs/1912.06611), for an independently formalized recurrence-based architecture in Coq. This is not a Lean verification of the present arrangement.

Recovered implementation sources:

- [Original Beukers Lean proof](https://github.com/ahhwuhu/zeta_3_irrational/blob/e8785315a01c8fbcddaa0fc03b3c8b29a61bc1f1/Zeta3Irrational/Basic.lean).
- [Recovered anchor archive](https://chatgpt.com/library?file_id=libfile_7d864b4d1a8081919896bab6a69af2f6&account_id=personal), `Zeta3Anchor/ArithmeticCriterion.lean`, containing `IRRATIONAL_OF_INTEGER_LINEAR_FORMS` and `BeukersArithmeticWitness.irrational`.

All formal status claims above are restricted to inspected source. The new combined spine remains B-Tier until its specified mathematical edges and bridges are implemented and checked under the authorized workflow.
