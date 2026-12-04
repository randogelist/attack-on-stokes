# O2 — unconditional signed injection budget and moving spectral prefix

Scope: actual periodic mean-zero native LH witnesses, nu>0, all
finite dimensions d>=2. For the critical high-dimensional problem
take q=d-4>0. The temporal weight order q below is any natural number.

Status: on-paper theorem and limitation; no native compiler pass or
universal high-dimensional admission is claimed. The dyadic admission
receiver is the source candidate O2PeriodicShellAdmission.lean at
3865718aee156d45f56fd680e734ffa267d46ebf.

## 1. Independent energy-class estimate: exponential kinetic depletion

Write e(t)=||u(t)||_2² and g(t)=||grad u(t)||_2², with the original
physical weak gradient. The periodic mean-zero Parseval/Poincare
calibration gives g>=e almost everywhere (nonsharp spectral gap one).
The original energy inequality and later-energy inequality imply

    e(t)+2nu int_s^t e(r) dr <= e(s)

for every t>=0 and almost every s in [0,t], and also for s=0.
For fixed t, put L(s)=e(t)+2nu int_s^t e(r) dr.
The kinetic integral is genuine: e is measurable by the physical raw
readout and bounded by e(0). Thus L is absolutely continuous,
L<=e a.e., and L'=-2nu e a.e. In particular

    (exp(2nu s)L(s))' = 2nu exp(2nu s)(L(s)-e(s)) <= 0 a.e.

Absolute continuity and the fundamental theorem of calculus imply

    exp(2nu t)e(t) <= L(0) <= e(0).

Consequently every actual trajectory with the same datum obeys

    e(t) <= ||a||_2² exp(-2nu t),  for every t>=0.

This is an all-trace bound, independent of any strong energy equality
or smooth time at which to restart. Using the sharp angular lattice
gap gives the stronger exponent 8*pi²*nu, but the nonsharp version
suffices here.

## 2. Unweighted absolute signed shell injection

Use the finite disjoint dyadic shells B_n, w=(t-S)^(q+1) and the
notation e_n, V_n, J_n from O2_DYADIC_SIGNED_INJECTION.md. In particular

    e_n(S+1)+2nu V_n = I_n+J_n,
    I_n = int_S^(S+1) w' e_n >= 0.

Write J_n^+=max(0,J_n), J_n^-=max(0,-J_n). For every shell,

    J_n^+ <= e_n(S+1)+2nu V_n,
    J_n^- <= I_n.

Both follow from the exact finite shell balance and nonnegativity.
For every finite set of shell indices I, sum these inequalities.
Disjointness, the full kinetic and gradient Parseval identities,
and the weighted kinetic defect inequality give

    sum_(n in I) J_n^+
       <= e(S+1)+2nu int_S^(S+1) w g
       <= int_S^(S+1) w' e <= kappa(S),

    sum_(n in I) J_n^-
       <= int_S^(S+1) w' e <= kappa(S),

where kappa(S)=||a||_2² exp(-2nu S) and int w'=1.
Thus the signed injections form an absolutely summable sequence:

    sum J_n^+ <= kappa(S),
    sum J_n^- <= kappa(S),
    sum |J_n| <= 2 kappa(S).

This is a genuine unconditional uniform estimate on every unit window.
Absolute convergence justifies summation of the exact shell balances;
Parseval and Tonelli on the nonnegative energies give

    sum J_n = -A(S,u),

where A is the same weighted kinetic defect as in the cap balance.
There is no assertion of vanishing A or absolute summability of
unweighted instantaneous triads.

## 3. Moving prefix of critical shell weights

For q>0 and any integer N>=0,

    sum_(n<=N) 2^(n q) J_n^+ <= 2^(N q) kappa(S).

Choose N(S)=floor(nu*S/(q*log 2)), and let R(S)=2^N(S).
Then

    R(S) -> infinity,
    sum_(n<=N(S)) 2^(n q) J_n^+
       <= ||a||_2² exp(-nu*S).

This is uniform in all actual LH paths with datum a. It shows
unconditional depletion of a geometrically growing prefix. For q=0
the unweighted estimate already covers every shell.

Combining this with the finite shell budget gives an explicit bound
on the terminal half-window for the finite Fourier region consisting
of these shells. For a finite union F(S) of shells n<=N(S), namely
all nonzero modes with rho<2^(N(S)+1), one obtains

    int_late finiteSq(d,q+2,F(S),u)
      <= 2^(2q+1)/nu *
           [C_(q,nu)*kappa(S)+||a||_2² exp(-nu*S)].

The finite terminal H^(q/2) moment has the analogous estimate from
the same budget. Neither statement controls the complementary region.

## 4. Remaining obstruction, not a closed endpoint

For q>0 the complete signed-injection receiver still needs the
weighted tail on the SAME selected late window:

    sum_(n>N(S)) 2^(n q) J_n^+.

The moving-prefix estimate is not a bound for this tail. Even an
exponentially small unweighted l¹ budget cannot ensure the weighted
l¹ budget. For example, for any eps>0 and q>0 take the scalar family

    J_n^+ = c*2^(-n q)/(n+1), n>N,
    J_n^+ = 0, n<=N,

with c chosen so that sum J_n^+ <= eps. The weighted sum is infinite.
This is only an abstract sequence obstruction, not an actual NSE
trajectory or counterexample to O2.

The remaining analysis must obtain genuinely uniform frequency decay
of the positive injection tail on actual nonlinear paths. The limit
S->infinity along moving finite cutoffs must not be interchanged with
the all-frequency limit at one fixed S. No universal critical
admission, A-tier promotion, or closure sign follows.

No compilation, hashing, provider pin change or branch change was
performed. The independent exponential and unweighted shell estimates
above are on paper, not native certified theorems.
