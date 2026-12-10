# WA07-H4 — quantitative Gowers long-window supply

Status: B-Tier literature-port derivation.
Date: 2026-12-10.

## 1. Published quantitative input

Teräväinen, *Quantitative Gowers uniformity of the primes in intervals of
length X^(5/8+epsilon)*, arXiv:2610.03707v2, Theorem 1.1, proves for every
fixed k>=2 and epsilon>0

  ||Lambda - Lambda_tilde_w||_{U^k(X,X+H]}
    << w^(-a_k) + exp(-(log X)^c)

uniformly for

  X^(5/8+epsilon) <= H <= X,

with w permitted up to exp((log X)^(1/10)).

For k=4 and a fixed admissible choice of w growing with X, this is stronger
than every prescribed negative power of log X.

The paper also notes that the same quantitative input yields arbitrary
log-power savings in fixed-complexity local-to-global linear-pattern
asymptotics after the standard generalized-von-Neumann/model calculation.

## 2. WA07 prime-window dictionary

In the H4 prime transport,

  X_arith = exp(B),
  ell ~ X_arith / h.

The active zero-wavelet grid has

  h < sqrt(X_arith) * (log X_arith)^2.

Hence throughout the active grid

  ell > sqrt(X_arith) / (log X_arith)^2.

For any fixed epsilon<1/8, the quantitative Gowers theorem applies whenever

  ell >= X_arith^(5/8+epsilon),

equivalently

  h <= X_arith^(3/8-epsilon).

Thus a substantial initial segment of the H4 zero-frequency grid is already
inside a published quantitative-prime-uniformity regime.

## 3. Connected-fourth consequence to port

The required fixed-complexity port is:

  quantitative U^4(Lambda-Lambda_model)
    + explicit Cramer-model four-point calculation
    + centering / repeated-index removal
    -------------------------------------------------
    PrimeConnectedFourthFlexibleLogSavingAt(delta)

for every fixed delta>0 on

  ell >= X^(5/8+epsilon).

Because the U^4 error is exp(-(log X)^c), the requested log^(4+delta) saving
is negligible compared with the available error budget.

This is a theorem-port / finite-complexity generalized-von-Neumann task, not a
new number-theory conjecture.

## 4. Remaining transition band

After this literature port, the unresolved prime-side WA07-H4 band is reduced
to

  sqrt(X)/(log X)^2
    <= ell
    < X^(5/8+epsilon),

or in zero frequency,

  X^(3/8-epsilon)
    < h
    < sqrt(X)*(log X)^2.

The endpoint epsilon can be taken arbitrarily small but fixed.  Thus the
essential transition is approximately

  X^(3/8+o(1)) < h < X^(1/2+o(1)).

This is much narrower than the original full moving range.

## 5. Relation to the October 2026 3/5 theorem

Matomäki--Pandey--Pliego--Teräväinen--Wang,
arXiv:2610.09567, proves qualitative Gowers uniformity down to
H>=X^(3/5+epsilon), and its underlying nilsequence decorrelation theorem has
arbitrary log-power savings.

However the published Gowers-norm corollary at 3/5 is deliberately kept
qualitative; the authors explicitly note that quantifying the inverse-theorem
step would be ineffective.  Therefore this source is not presently promoted
to a log^(4+delta) H4 donor without an additional quantitative
generalized-von-Neumann port.

It remains a promising extension from 5/8 toward 3/5, but not a closed
log-saving endpoint in the current register.

## 6. Almost-all intervals theorem

Matomäki--Radziwill--Shao--Tao--Teräväinen, Invent. Math. 244 (2026), proves
almost-all short-interval higher uniformity down to H>=X^(1/3+epsilon), with
exceptional sets of arbitrarily large logarithmic saving.

This range contains the whole WA07-H4 terminal window.  But its published
Gowers-uniformity conclusion at higher order is qualitative in the
w->infinity/X->infinity sense.  Quantitative exceptional-set control by itself
does not provide the required fourth-connected log saving.

Consequently it is not yet a direct unconditional supply of the WA07-H4 leaf,
though it strongly suggests that the remaining transition problem is a
quantification/connected-cumulant issue rather than a qualitative
pseudorandomness issue.

## 7. Updated upper frontier

The preferred decomposition is now:

  [PUBLISHED quantitative Gowers, ell >= X^(5/8+epsilon)]
      -> theorem-port
      -> H4 connected donor on h <= X^(3/8-epsilon)

  [OPEN transition connected-fourth saving]
      -> h in X^(3/8-o(1)) .. X^(1/2+o(1))

  union
      -> CriticalHighShellCenteredPairSumFlexibleLaw
      -> WA04
      -> WA01.

No Montgomery proof is claimed until the transition band and the face/ELI
sector are closed.
