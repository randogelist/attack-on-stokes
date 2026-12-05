# Arithmetic window reduction (B-Tier), 2026-12-05

The target remains prime–integer orbit-minimum total variation; no universal
Collatz closure is sought. No new global axiom, compilation or audit.

## 1. Balanced periodicity
At a fixed time j the exact affine identity is
T^j(2^j u+r)=3^a u+T^j(r), with a=oddCount(j,r), and the odd count is
unchanged by the shift. Equal odd counts on r and r+d therefore make
the two affine slopes identical. Their equality of values is equivalent
before and after translation by 2^j u. For j<=t any multiple of 2^t is
also a multiple of 2^j. Taking the existential over j proves the exact
balanced-merge residue identity. Only the quantitative 2026 arXiv
coalescence bound is needed as an external dynamical input.

## 2. Finite arithmetic smoothing
Let X>=2, 1<=H<X. For m=1,...,X put
a_m=1_{m prime}/pi(X), b_m=Lambda(m)/X.
Let K(m,n)=1/H if m<n<=m+H, zero otherwise.
Both forward-shift laws use the same nonnegative kernel with column mass
one on n=1,...,X+H. Consequently
  ||Ka-Kb||_1 <= sum_m |a_m-b_m| = A_X.
The original windowMass is Ka by exact pair reindexing. The general
kernel contraction and the column identity are Lean source candidates;
the specific pair reindexing remains an explicit finite lemma.

On the interior H+2<=n<=X put a=n-H-1. Then
  (Kb)(n) = (psi(a+H)-psi(a))/(XH)
and the comparison law has mass 1/X. Cauchy–Schwarz on these interior
windows bounds their L1 error by sqrt(V(X,H)/(X H^2)), with
  V(X,H)=sum_{1<=a<=X}|psi(a+H)-psi(a)-H|^2.
The remaining at most 2H+1 indices have pointwise total mass at most
(1+log X)/X, since Lambda(m)<=log X. Hence
  windowDefect <= A_X + sqrt(V/(X H^2))
                    + (2H+1)(1+log X)/X.
This holds with the actual cutoff definitions and no prime distribution
hypothesis. The exact finite variance bound still needs its Lean proof.

## 3. Arithmetic weight normalization
Write L=log X, P=pi(X), theta=sum_p log p, Delta=PL-theta>=0,
and E=sum_{m<=X, m not prime} Lambda(m).
On primes, insert the constant L/X between 1/P and log p/X. Summing
the triangle inequalities and then including nonprimes gives
  A_X <= |1-theta/X| + 2 Delta/X + E/X.
The usual proper-prime-power estimate gives E=O(sqrt X log^2 X).
A theta upper bound O(X) gives P=O(X/log X), by separating p<=sqrt X.
Splitting the log deficit at Y=X/(log X)^2 gives
  Delta <= Y log X + 2 P log log X
        = O(X log log X / log X).
Under RH's theta error, A_X=O(log log X/log X).

With H=1+ceil(log^4 X), the explicit Selberg-type premise in Inputs.lean
gives sqrt(V/(XH^2))=O(1/log X); the boundary term is
O(log^5 X/X). Therefore
  windowDefect(X,H)=O(log log X/log X)
                 =o(sqrt(log log X/log X)).
This is stronger than the required pure arithmetic error and is uniform
over all bounded observables, without any information about orbit minima.
All constants can be chosen independently of the observable.

## 4. Remaining work
The literal AHVRPNT sharp reconstruction hypothesis alone is not being
identified with RH. The RH-to-Selberg and RH-to-theta adapters remain
explicit, as does the exact arXiv coalescence specialization.
The finite arithmetic reindexing, interior variance identity, Cauchy–
Schwarz proof and scalar asymptotic absorption are next formal targets.
No new compiler result has been observed for the previous E04 retry.
