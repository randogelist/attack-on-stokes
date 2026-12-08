# Finite Poisson master residual and affine window edges — UNCOMPILED

Preparation baseline: 51dc236b1f75a9c1008511c9824b74495fce3e74. New modules only. No local or native Lean,
Lake, kernel audit, compiler submission, canonical-index change or evidence
promotion. Existing and concurrent files are preserved.

Let w(n)=2^(-n), a(n)=w(n) logistic(x(n)), b(n)=w(n) logistic(t(n)).
Let S=sup_n |a(n)-b(n)|. With the fixed kernel K(m,n)=1/(16(n-m)^2+1)
define the finite square-matrix residual

    E_K = max_{0<=m<=K} |sum_{n=0}^K (a(n)-b(n))*K(m,n)|.

The existing row bound is <=1/4 off the diagonal. For m<=K the error is
at most E_K+S/4, while m>K implies error <=w(K+1). Taking the supremum
and separating these two cases yields

    S <= max(w(K+1), 4 E_K/3),
    E_K <= 5 S/4.

No infinite probe evaluation is required. The finite scalar detects the
entire tower convergence for ANY K(r) tending to infinity. In particular
K(r)=r suffices, without a uniform raw-coordinate convergence rate.
This is full convergence in r, not a cofinal subsequence assertion.

## Literal arithmetic exit

For a target raw value t_m and a chosen delta>0, define the positive gap

    gamma_m(delta) =
      w(m) min(logistic(t_m)-logistic(t_m-delta),
               logistic(t_m+delta)-logistic(t_m)).

If the finite residual error budget is < gamma_m(delta), then
|x_m-t_m|<delta by strict monotonicity of the logistic map.

For an eligible affine system S its literal packed index is
4*affineCorrelationTaskCode(S)+2. At X>0 the raw value is C_S(X)/X
and the target is its literal singular series sigma. At endpoints X,Y
the two finite matrix budgets can therefore bound prefix errors by
delta_X X and delta_Y Y. If the upper contamination is <= C and

    delta_X X + delta_Y Y + C < sigma (Y-X),

then there exists X<n<=Y with all affine forms prime. This is a direct
use of AffineFiniteWindowError's existing finite arithmetic identity,
not a new assumed arrow from Herglotz to prime-pattern existence.

## Evidence boundary

The finite matrix has finitely many entries, but some inputs (e.g. the
global Cayley supremum and singular series) need not be computationally
available. No finite residual or window margin was actually evaluated.
No unconditional conjecture conclusion is claimed. The approximate
one-point presentation, V34 arithmetic checks and all imported source
candidates remain open. No new axiom, sorry or admit declaration.

## Future native checks

    +MasterPackage.FinitePoissonResidualEdges_uncompiled:leanArts
    +MasterPackage.FinitePoissonMasterWindowEdges_uncompiled:leanArts
    +MasterPackage.FinitePoissonMasterAudit_uncompiled:leanArts
