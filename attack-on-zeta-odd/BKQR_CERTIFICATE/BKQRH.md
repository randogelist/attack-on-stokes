# BKQRH at orders five and seven

The sole conjecture on the paper route is [BKQRH](https://github.com/randogelist/BKQRH/blob/1acc6b9a161278d380286325125d5b377eafda54/README.md).
The [Lean statement](BKQR_CERTIFICATE/BKQRH.lean) keeps three other mathematical
inputs explicit. The [Apéry specialization](BKQR_CERTIFICATE/Apery.lean) supplies
one of them. Two proofs remain for an implication with BKQRH alone.

```lean
theorem zeta_five_seven_of_bkqrh (hp : PrimeLimitEvaluation) (ha : AperyAtThree)
    (hd : DiskBounds) (cx : CX_BKQRH) :
    Irrational (riemannZeta 5).re ∧ Irrational (riemannZeta 7).re
```

All names below belong to `BKQ.Certificate.Strip`. The construction adapts
the [odd-zeta source](https://github.com/randogelist/attack-on-stokes/tree/30681309d7682ceb37579e1e6e98d0fc06dd070b/BKQRH_OZI)
to these two orders. The dyadic hypothesis, the eta enclosure, the level-16 seed,
classical RH and OZI play no role here.

## Exact target

[CertifiedInputs](BKQR_CERTIFICATE/CertifiedInputs.lean) names the intended
statement directly with the original project conjecture.

```lean
def BKQRH_57 : Prop :=
  BKQ.PrimeBKQRH → (Irrational (riemannZeta 5).re ∧ Irrational (riemannZeta 7).re) ∧ CofinalChecks
```

This is a definition of the goal. The reductions explicitly take the form

```lean
BKQ.PrimePolynomialWeyl → ZetaEnclosures → BKQRH_57
BKQ.PrimePolynomialWeyl → EM12Estimate → DiskSampleAccuracy → BKQRH_57
```

The general prime cancellation theorem remains to be supplied in Lean.
For the disk one can either prove the two uniform enclosures directly or
prove the Euler–Maclaurin estimate and the 26 derivative comparisons.
The extra inputs are ordinary mathematical proof obligations. Their
presence prevents a claim of Lean verification from BKQRH alone.

## What is assumed

[PrimeBKQRH](BKQR_CERTIFICATE/Spine/Strip/Continuation.lean) requires an analytic
continuation $B$ off $1,2$ of the double series on $\Re s>2$, built from the
[ordered prime-pair limits](BKQR_CERTIFICATE/Spine/Strip/PrimePairs.lean).
The cutoff $X$ tends to infinity first at fixed factorial level, then the
level tends to infinity. The conjectural part is

$$
0<\Re s<1,\quad B(s)=0\quad\Longrightarrow\quad \Re s=1/2.
$$

| Lean input | Mathematical content | Role |
|---|---|---|
| [PrimeLimitEvaluation](BKQR_CERTIFICATE/Spine/Strip/Series.lean) | In positive indexing, the coefficients are $1/n$ for an irrational row and $1$ for a rational row. | Identifies the continuation using the [prime calculation](https://github.com/randogelist/BKQRH/blob/1acc6b9a161278d380286325125d5b377eafda54/PROOF.md). |
| [AperyAtThree](BKQR_CERTIFICATE/Spine/Strip/Mass.lean) | Apéry's theorem for $\zeta(3)$. | Bounds the normalized parameter by $1/4$. |
| [DiskBounds](BKQR_CERTIFICATE/Spine/Strip/Disk.lean) | Nonzero denominator, a residual of norm at most $9/200$ and Lipschitz constant at most $13/50$. | Guarantees a fixed point and bounds its real part. |

The coefficient calculation uses the harmonic-tail expansion, polynomial
equidistribution at primes and the prime number theorem in fixed progressions.
It treats both rational and irrational rows. It assumes no answer at either
order. Apéry is an established theorem. The disk bounds follow on paper from
the [analytic estimates and finite table](https://github.com/randogelist/BKQRH/blob/1acc6b9a161278d380286325125d5b377eafda54/DISK.md).

## Reducing the auxiliary assumptions

* [Apery](BKQR_CERTIFICATE/Apery.lean) uses $\psi(x)/x\to1$ and
  $1<\log(21)/3$ to obtain the eventual denominator estimate for the
  project’s Beukers proof. Its two conclusions are joint irrationality and
  the existence of successful finite checks above any prescribed pair of
  lower bounds.
* [Enclosures](BKQR_CERTIFICATE/Spine/Strip/Enclosures.lean) derives all three
  disk bounds from $|\zeta(c+z)-A(z)|\le1/50000$ and
  $|D(c+z)-J(z)|\le1/50000$ on $|z|\le1/4$. The
  [quartic coefficients](BKQR_CERTIFICATE/Spine/Strip/Polynomial.lean)
  are exact rational pairs. The division and derivative estimates are part
  of the proof.
* [Primes](BKQR_CERTIFICATE/Primes.lean) connects the ordered limits to
  the [polynomial cancellation theorem](../../BKQRH_OZI/BKQRH_ODD_ZETA_IRRATIONALITY/Spine/PrimePolynomial.lean)
  used by the adjacent project. The required limit for every real polynomial
  $Q$ of positive degree with irrational leading coefficient is
  $\pi(X)^{-1}\sum_{p\le X} e^{2\pi i Q(p)}\to0$. This is an established
  theorem about primes. A Lean proof of this general input is outstanding.
* [Native](BKQR_CERTIFICATE/Native.lean) is the joint source entry for
  these reductions. [Build records](README.md) identify precisely which
  entries have native work checks.

## Short proof for these two orders

Let $a_k=\zeta(2k+1)-1$ for $k\ge1$. Their sum is $1/4$ by summing
$1/(m(m^2-1))$ over $m\ge2$. Let $\rho$ be the sum of $a_k$ over the
rational rows. As $a_{k+1}\le a_k/4$, Apéry implies $0\le\rho\le 1/16$.
The coefficient law and analytic continuation give

$$
4 B(s)=(1-u)\zeta(s)+u\zeta(s-1),\qquad u=4\rho\in[0,1/4].
$$

Write $c=0.67+14.15i$, $D(s)=\zeta(s)-\zeta(s-1)$,
$H(s)=\zeta(s)/D(s)$ and $R(s)=s-c-\frac43(H(s)-1/8)$.
On the closed disk $|s-c|\le0.22$ the polynomial estimates in the disk
lemma give $D\ne0$ and

$$
|R|\le\tfrac43(0.007+0.042\cdot0.22+0.017+0.00005)<9/200.
$$

In fact $|P'-3/4|<0.193$ and the Cauchy error is at most $0.00005/0.03$.
Multiplication by $4/3$ gives a derivative bound below $13/50$ for $R$,
hence the Lipschitz bound by convexity. The map
$s\mapsto c+R(s)+\frac43(u-1/8)$ takes the closed disk into itself
since $9/200+1/6<0.22$. It is a contraction. At its fixed point
$H(s)=u$, so $B(s)=0$. Taking the real part gives

$$
\Re s\ge 0.67-9/200+\tfrac43(u-1/8)
=\tfrac{11}{24}+\tfrac{16}{3}\rho.
$$

The disk is contained in the strip. One application of BKQRH gives
$\Re s=1/2$ and therefore $\rho\le1/128$. A rational row at order
$r\in\{5,7\}$ contributes at least $2^{-r}+3^{-r}>1/128$, a contradiction.
At order seven the first term alone would give equality. This argument
avoids reflection, differentiation of the zero and the full odd-zeta theorem.
The bound $1/128$ by itself does not exclude order nine.

## Exact finite checks

[Adaptive.lean](BKQR_CERTIFICATE/Adaptive.lean) uses the linear kernel
$1-2\lVert t(p)-t(q)\rVert$ on all ordered pairs, including the diagonal.
Each order must have positive mass and an average strictly between $7/16$ and
$9/16$. The Boolean test uses rational arithmetic. The Lean indices for
the order, kernel exponent and factorial level are all zero based.

For the first shared example the Lean test is `checkBoth 1 541`.
The [standalone checker](witness/adaptive.py) uses the harmonic sum
through $p-1$ and counts each off-diagonal pair twice. Each entry below
is the floor of $10^9$ times the average, with the number of positive
weights in parentheses.

| Modulus | Inclusive cutoff | Order five | Order seven |
|---|---:|---:|---:|
| $2!$ | 541 | 561568186 (24) | 512794645 (15) |
| $3!$ | 1597 | 505384769 (28) | 559050110 (20) |
| $4!$ | 6217 | 508526440 (20) | 560089568 (14) |

Two integer calculations agreed on all six results. One accumulated the
weighted distance over all ordered pairs at each recorded cutoff. The other
maintained the sum over unordered pairs as each prime entered the window.
The inequalities were compared by cross multiplication before taking floors.
These examples have no individual Lean evaluation claim, and finite successes
alone do not establish irrationality.

[Characterization.lean](BKQR_CERTIFICATE/Characterization.lean) uses the stronger
quantifier order

$$
\forall J\ \exists j\ge J\ \forall N\ \exists X\ge N,
\quad \mathrm{checkBoth}(j,X)=\mathrm{true}.
$$

With the evaluated pair law, irrational rows have limiting average $1/2$ and
rational rows have limiting average $1$. Hence the quantified test is equivalent
to joint irrationality. A rational row would eventually exceed $9/16$ at every
sufficiently large level for every sufficiently large cutoff at that level.
The cutoff may depend on the level. There is no estimate for a prescribed
diagonal cutoff such as $1+2^{j+2}j!$.


## Numerical scope of the disk certificate

[DiskCertificate](BKQR_CERTIFICATE/Spine/Strip/DiskCertificate.lean) separates
the analytic Euler–Maclaurin remainder at cutoff 16 and order 12 from
26 Taylor comparisons. [DiskSamples](BKQR_CERTIFICATE/Spine/Strip/DiskSamples.lean)
uses a common allowance of $10^{-6}$ for the distance between each analytic
Taylor coefficient and its tabulated center.

The [integer calculation](witness/disk_samples.py) encloses the same
Taylor coefficients of the explicit approximant using scaled integer disks
of unit $10^{-36}$. It checks the two tables at degrees 0 through 12 against
the values in the Lean files. For all 26 centers the sum of absolute coordinate
differences plus the error radius was below $2\cdot10^{-9}$. The logarithm,
exponential and analytic remainder estimates are documented in the
[disk calculation](https://github.com/randogelist/BKQRH/blob/1acc6b9a161278d380286325125d5b377eafda54/DISK.md).
The external comparisons do not supply a Lean proof of the analytic
coefficients or the Euler–Maclaurin remainder.
