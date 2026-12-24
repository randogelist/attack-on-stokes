# PCD FK / GP: four-module q=1,2,3 Lean proof frontier

Version: `PCD_FK_Q123_FOUR_MODULES_v0_3_0_SOURCE` (2026-10-11)

**Mathematical target:** nearest-neighbor **wired random-cluster model** on Z^d,
integer q=1,2,3 and d=3,...,11. The distinction between finite FK roots,
physical criticality and cross-branch analytical predictions is intentional.

## Requested four Lean files

1. `PCD/PcInf.lean`: exact integer-coefficient finite FK partition/connectivity
   polynomials, the physical positive-percolation set and
   `pcInf(I,d,q) = sInf {p in [0,1] | I.theta(d,q,p)>0}`.
   The actual infinite-volume FK measure is not yet constructed inside Lean.
2. `PCD/PcTheo.lean`: selected exact polynomial root
   `(R+1)*C_R(v_R) = Z_R(v_R)` and `p_R=v_R/(1+v_R)`,
   `pcTheo(d,q)` = unique epsilon-limit of the chosen finite roots.
   Root existence/uniqueness for actual lattice boxes has not yet been
   formalized; the limit definition does not hide a claimed root witness.
3. `PCD/PcNumerics.lean`: R,m diagonal, exact R=1,m=2 FK solution,
   analytical cross-branch q=1,2,3 predictions and q2 rational check.
4. `PCD/PcIdentification.lean`: Lean epsilon-squeeze for
   `pcInf(I,d,q) = pcTheo(vRoots,d,q)` under explicit finite-volume
   monotonicity, root correctness, subcritical and supercritical estimates.
   The classical FK physical sharpness theorem is a mathematical dependency,
   NOT proven in this Lean package.

The `PCD/Q3*.lean` modules are the user's original q=3 square-loop
**model** eight-digit certificates and are included unmodified.
`Main.lean` imports all four modules and the q3 certificate.

## Correct use of `p_c_inf = p_c_theo`

Let theta(d,q,p) be the wired infinite-volume probability that the origin
belongs to an infinite cluster. Let

    p_inf(d,q) = inf {p in [0,1] : theta(d,q,p) > 0}.

For radius R>=1, wire the boundary of Lambda_R=[-R,R]^d and define

    Z_R,d,q(v) = sum_{A subset E_R} q^(k_w(A)) v^(|A|),
    C_R,d,q(v) = sum_{A subset E_R, 0 connected to boundary via A}
                              q^(k_w(A)) v^(|A|).

Choose m(R)=R+1 and let v_R>0 solve

    m(R)*C_R,d,q(v_R) = Z_R,d,q(v_R),
    p_R = v_R/(1+v_R).

The standard FK stochastic monotonicity together with the 2019 Duminil-Copin,
Raoufi, Tassion sharpness theorem yield, for a<p_inf<b,

    W_R(a) <= exp(-c(a)*R) < 1/(R+1) < theta(b) <= W_R(b)

for sufficiently large R, where W_R(p) = C_R(p/(1-p))/Z_R(p/(1-p)).
Finite strict monotonicity then gives a<p_R<b eventually. Hence

    p_inf(d,q) = lim_R p_R = p_theo(d,q).

This analytical argument needs **external established FK theorems**, but no
experimental/numerical threshold values. The *Lean proof* currently proves
only the abstract squeeze and conditional identification, not the external
FK lemmas or a complete construction of FK wired measure and lattice boxes.
These must not be mistaken for an unconditional Lean proof of physical pc.

Reference: H. Duminil-Copin, A. Raoufi, V. Tassion (2019),
"Sharp phase transition for the random-cluster and Potts models via decision
trees", *Annals of Mathematics* 189(1), 75-99, Theorem 1.2.
https://annals.math.princeton.edu/2019/189-1/p02

## Exact finite FK root and explicit R,m choices

For each d,q, the diagonal is

    R     1  2  3  4  8  ...
    m     2  3  4  5  9  ...  = R+1.

R=1 is special: only the origin is interior; after wiring the boundary,
its 2d incident bonds become parallel edges. The other edges cancel from
Z/C. Writing A(v)=(1+v)^(2d)-1, the exact finite partition sums are,
up to a common strictly positive factor,

    Z_1(v) = q + A(v),       C_1(v) = A(v).

Thus for R=1,m=2,

    2*C_1(v)=Z_1(v)  <=>  (1+v)^(2d)=1+q,
    p_(R=1,m=2)(d,q) = 1-(1+q)^(-1/(2d)).

This is an EXACT finite FK estimator. Larger R roots are NOT calculated
in this package; their equations and convergence theorem are supplied.
Do not confuse the separate cross-branch values with computations using
R>=2.

## Cross-branch formulas and numerical values

Set sigma=2d-1 and p_star=0.2488113570536495 (q=1 d=3 calibration).

For q=1, define

    H(s) = 1 + 50/s^2 + 150/s^3 + 4655/(2 s^4) + 45650/(3 s^5)
           + 459995/(3 s^6) + 2726235/(2 s^7)
           + 649160335/(48 s^8),
    lambda = (5 p_star)^20 - H(5),
    p_1(d) = [H(sigma)+lambda*(5/sigma)^9]^(1/20)/sigma.

This q=1 formula embeds one external numerical reference value in lambda;
its d=3 agreement is **calibrated, not a blind prediction**.

For q=2, GP-4 rational:

    A(s)=s^4+s^2+3s+15,
    p_2(d)=2*A(sigma)/(sigma^5 + A(sigma)).

For q=3, original square-loop coexistence prediction:

    x=2^(1/d),    v_B=2(x-1)/(2-x),
    t_B=2(x-1)/(4-x),
    Delta=(d-1)/2*log(3/2)*[t_B(d)/t_B(2)]^4,
    p_3(d)=v_B*exp(Delta)/(1+v_B*exp(Delta)).

One unified odds expression at q=1,2,3 is

    L1(q)=(q-2)(q-3)/2,
    L2(q)=(q-1)(3-q),
    L3(q)=(q-1)(q-2)/2,
    W_i(d)=p_i(d)/(1-p_i(d)),
    W(d,q)=W_1(d)^L1(q)*W_2(d)^L2(q)*W_3(d)^L3(q),
    p_cross(d,q)=W(d,q)/(1+W(d,q)).

This is a finite interpolation among the three branch formulas, **not** a
physical derivation for general real q or for q outside {1,2,3}.

All 27 values (the exact finite FK R=1,m=2 column, the preferred
cross-branch prediction column and the alternative continuation column) are in `ESTIMATES_Q123_D3_D11.csv`.
Reproduction: `python recompute_estimates.py` (optional; needs mpmath).

## Alternative unified calibrated continuation (Oct 10 cross-branch)

Also retained in `PcNumerics.lean` as `pContinuous` and
`pCrossContinuous`, with a separate CSV column. This is an **alternative**
to the best-branch 20th-root / GP4 combination above.

For q=1,2 let x=1/(2d-1), lambda=kappa*q,

    kappa=12.9550201555496356148776506726,
    a2=(8-3q)/2, a3=3a2, a4=3(68-31q+q^2)/2,
    a5=(8664-3798q-11q^2)/12,
    a6=(78768-36714q+405q^2-50q^3)/12,
    F=a2*x^3+a3*x^4+a4*x^5+(a5+lambda*a2^2)*x^6
      +(a6+2*lambda*a2*a3)*x^7,
    tau=x+F/(1+lambda*F),
    p_cont=q*tau/[1+(q-1)*tau].

For q=3, `pCrossContinuous` selects `pQ3` instead. The parameter kappa
was chosen by calibration at q=1,d=3: `p_cont(3,1)=0.24881182`.
All cross-branch predictions are mathematical approximations; physical
error bounds are not established.

## Proof status & how to run

- Complete unmodified q3 model certificates from the previously validated
  `PCD_Q3_8DIGIT_LEAN_v0_1_2_FIX2` package, not certificates of physical p_c.
- Nine q2 rational 8-digit inequalities included as proposed Lean proofs in PcNumerics; compilation is pending.
- New q=1 cross-branch decimals and all 27 table rows are high-precision
  calculated *estimates*, not Lean eight-digit enclosures.
- The new 4-file FK extension has **not been Lean compiled here**; no Lean
  executable is available. This must be confirmed by native Lean 4.33.0.
- No `sorry`, `admit`, project postulates or forged physical identification.
- Windows `run.cmd` compiles each module and checks audit output using the
  existing user Lean 4.33.0 + cached Mathlib. No downloads or WSL required.

Remaining rigorous Lean goals:
(A) instantiate FiniteFK with actual nearest-neighbor boxes and wired cluster
count; (B) prove the finite root exists and is unique; (C) formalize monotone
W_R and FK sub/supercritical estimates; (D) prove FK finite correction limits
match or bound the analytic square-loop prediction. The fixed p_i formulas
are not known to equal p_inf(d,q).
