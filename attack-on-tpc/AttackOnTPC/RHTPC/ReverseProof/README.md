# Reverse implication from twin primes to RH

**Pre-Lean source · 20 December 2026 · Static review only**

This is an additive source package for the existing [attack-on-tpc library](https://github.com/randogelist/attack-on-stokes/tree/d32567c2ccf2e84b00ecaae961fb281e65088019/attack-on-tpc). It uses the project toolchain Lean 4.33.0. It contains the new modules only, with repository-relative paths. The root is `AttackOnTPC.RHTPC.ReverseProof.main`. No project configuration or earlier source needs replacement.

The statements in this package are drafts. No Lean execution, kernel check or worker result is claimed. The axiom requests at the end of the root are for a later build. The absence of proof placeholders does not discharge an explicit argument of a theorem.

## What the root accepts

| Theorem | Inputs | Conclusion |
| --- | --- | --- |
| `analytic_tpc_iff_Q` | None | Divergence of the parity mass is equivalent to cofinal shifted-LCM equalities |
| `tpc_iff_cofinalQ` | None | Ordinary TPC is equivalent to those equalities |
| `gp_tail_iff_Q` | None | The project's GP tail floor is equivalent to those equalities |
| `mellinRates_of_remainder` | HolomorphicMellinRemainder | The exact existing MellinRates statement |
| `rh_from_tpc` | HolomorphicMellinRemainder, mixed sieve CX, TPC | RH |
| `rh_from_Q` | HolomorphicMellinRemainder, mixed sieve CX, cofinal equalities | RH |
| `rh_from_analytic_tpc` | HolomorphicMellinRemainder, mixed sieve CX, divergent parity mass | RH |
| `rh_from_joint_cutoffs` | HolomorphicMellinRemainder, cofinally many twin starts satisfying the sieve inequality there | RH |
| `rh_from_fourth_bound` | HolomorphicMellinRemainder, cofinal fourth-power bound | RH |

The direction RH implies TPC and the exact zero-supremum growth formula are outside this source package.

## Arithmetic and analytic versions of TPC

The natural-number quotient is stored as a numerator and a positive denominator. For the shifted LCM, an integer enters exactly when it is positive and either it or its translate by two is nonprime. At an odd index the denominators are equal. Equality of the numerator products forces every positive monotone factor to remain unchanged.

In `OddQuotient.lean`, the divisor tests at primes and at prime squares show that an equal index $2m+1$ is squarefree and that every prime factor starts a twin pair. If all of them were at most $N$, the index would divide $N!$. Consequently

$$
Q(2m)=Q(2m+1),\qquad N!<2m+1
\quad\Longrightarrow\quad
\exists p>N,\quad p\mid 2m+1,\quad p,p+2\text{ prime}.
$$

The direct route avoids the full shifted-LCM quotient formula. The converse uses the two changed floors at a prime index.

In `ParityKernel.lean` the sampled parity mass is

$$
\sum_{\substack{p\le 2X\\p,p+2\ \mathrm{prime}}}
\log p\sum_{X\le n<2X}
\mathbf 1_{\lfloor n/p\rfloor\ \mathrm{odd}}\log((n+1)/n).
$$

For fixed $p$ and $X\ge 2p$ the inner sum lies between $1/8$ and $1$. Pairing cells at distance $p$ gives the lower bound. One arbitrarily large twin start therefore suffices for each requested threshold on all later samples.

The optional theorem `rh_from_log_ratio` takes the exact finite identity `LogParityIdentity factorialLogF shiftedLogQ`. For the single logarithmic average at $Y=2X$, `rh_from_average` additionally takes `StirlingBaseline factorialLogF`. Neither extra input occurs in `rh_from_analytic_tpc` or `rh_from_Q`.

## Where the analytic proof stops

The paper argument supplies a candidate explanation for `HolomorphicMellinRemainder`. A Lean proof of this proposition is still required. It is the only additional analytic parameter of the main reverse theorem. The mixed sieve inequality remains conjectural and TPC is assumed.

Write

$$
M(s)=\sum_{n\ge2}U_n n^{-s-2},\qquad J(s)=s(s+1)M(s),\qquad L(s)=(s-1)\zeta(s)
$$

with the regular value for $L$ at one. The goal is to construct a holomorphic $E$ on $\Re s>1/2$ whose derivative identity on the original germs reads

$$
J'(s)=E(s)-L'(s)/L(s).
$$

The exact form in `LogRemainder.lean` asks for the Taylor coefficients at $s=(t+2)^2+i\tau$ with $t\ge1$. The argument in the expansion is $s-z$, so the derivative with respect to $z$ carries a minus sign. In `MellinDifference.lean` the discrete second difference, rounding bound, and finite summation by parts include the two upper endpoint terms. They are preparatory lemmas. They do not yet imply the holomorphic remainder in the Lean source.

To supply that proof, pass the finite summation by parts to the Dirichlet series, control the second-difference remainder locally uniformly, differentiate on the absolutely convergent half-plane, and identify the germs of the normalized rows. For the remaining prime powers the sum starts at exponent two. Its normal convergence holds for $\Re s>1/2$. In the notation of the paper proof, the candidate is

$$
E(s)=1-\zeta(s)+\frac1{s-1}
      -\sum_{p\ \mathrm{prime}}\sum_{j\ge2}\frac{\log p}{p^{js}}
      +A(s).
$$

At one the two singular terms cancel. The holomorphic correction $A$ comes from the rounding and second-difference remainders.

## What follows from that identity in the draft

1. `LogRemainder` factors the regularized zeta function locally and handles the value assigned at a pole. Its logarithmic derivative contributes the multiplicity to the residue.
2. `MellinGerm`, `LocalPoles`, and `DiskPoles` rescale each germ and subtract the finitely many principal parts in the closed disk. `PoleZeros` and `PoleGeometry` supply reflection, real-axis exclusion and disk separation.
3. `UnitContinuation` uses uniqueness of the Cauchy expansion. `DiskFractions` subtracts the geometric series. `PoleWindow` applies the operator $v_n\mapsto v_{n+1}-p v_n$ once for each other pole parameter. The distinguished constant survives because $p\ne1$. This gives a lower bound in every sufficiently late window.
4. `RealRecurrence` inverts the two linear factors on the real disk. `PoleRates` and `PoleScale` give exponential separation. `MellinDisk` assembles these facts into `MellinRates`.
5. The existing `deficitTest_of_rates` and `rh_of_deficit` supply the final implication. The separate `SmallCutoffs` route uses the existing power estimate to rule out cofinally small values of $B$ under failure of RH.

The exact fourth-power hypothesis is $\forall\varepsilon>0,\ \forall N,\ \exists X\ge N,\ B(X)\le X^{4+\varepsilon}$. No primality restriction is imposed in that version. It is an alternative sufficient input and is not proved here.
