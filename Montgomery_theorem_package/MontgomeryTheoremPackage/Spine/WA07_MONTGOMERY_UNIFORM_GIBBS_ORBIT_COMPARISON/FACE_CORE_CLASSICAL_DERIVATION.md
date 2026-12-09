# WA07-F — classical derivation of the thin Bessel core

Status: B-Tier theorem-port derivation. No new Montgomery assumption.

Let

  T = H+2,
  L = 1+log T,
  lambda = T/L,
  U = T/L^3.

The canonical positive-face weights are

  w_gamma = 2 m_gamma (1-gamma/T)/gamma,

for distinct critical-line ordinates, with analytic multiplicity m_gamma.

Assume the shared classical critical support obtained from Riemann-von Mangoldt under RH:

  N(V) <= C V(1+log V),
  R(V) := 2 sum_(gamma<=V) m_gamma/gamma
       = (log V)^2/(2*pi) + O(log V).

These are theorem-port facts, not WA07 research inputs.

## 1. Core retains the full leading mass

The full Fejer mass is at most R(T). The core mass obeys

  M_core
    = 2 sum_(gamma<=U) m_gamma(1-gamma/T)/gamma
    = R(U) - 2N(U)/T.

Hence

  M_full - M_core
    <= R(T)-R(U) + 2N(U)/T.

Now

  log U = log T - 3 log L,

so

  (log T)^2-(log U)^2
    = 3 log L (log T + log U)
    = O(log T log log T)
    = o((log T)^2).

The R(V) error contributes O(log T), and

  N(U)/T
    << (U log U)/T
    << 1/(log T)^2.

Therefore

  M_full - M_core = o((log T)^2).

This is exactly the first field of `FaceCoreAsymptotics`.

## 2. Core cardinality

Let D(U) be the number of DISTINCT core ordinates. Since each distinct zero has multiplicity at least one,

  D(U) <= N(U) << U log U << T/L^2.

No simplicity hypothesis is used.

## 3. Core entropy via square-root Cauchy

`FaceCoreEntropy_uncompiled.lean` proves the deterministic inequality

  E_core
    <= D(U) + 2 sqrt(lambda) sqrt(D(U)) sqrt(M_core).

The reciprocal-mass asymptotic gives

  M_core <= R(U) << L^2.

Therefore

  E_core
    << T/L^2
       + sqrt(T/L) * sqrt(T/L^2) * L
    << T/L^2 + T/sqrt(L)
    << T/sqrt(L).

The natural Gibbs pressure scale is

  lambda L^2 = (T/L)L^2 = T L.

Thus

  E_core / (lambda L^2)
    << L^(-3/2) -> 0.

This is exactly the second field of `FaceCoreAsymptotics`.

## 4. Consequence

Consequently the shared classical zero-count port plus RH should theoremically supply

  FaceCoreAsymptotics
    -> FaceCoreBesselLower
    -> FaceTorusSaturation.

Combined with the fixed-slack ELI MGF donor:

  ELI + RH + classical zero count
    -> WA07-F
    -> WA05
    -> WA02 and WA03.

The face sector therefore contains no additional Montgomery-specific research leaf beyond ELI.

## 5. Formal work still required

The remaining Lean work in this classical derivation is finite reindexing and asymptotic rate absorption:

1. identify core packet coordinates with `ZetaCriticalZeroUpToHeight U`;
2. prove `D(U) <= criticalZeroCount U` using positivity of analytic multiplicity;
3. prove the Fejer core mass lower bound `R(U)-2N(U)/T <= M_core` (in fact equality);
4. insert the `CriticalZeroCountSupport` estimates;
5. discharge the two epsilon quantifiers of `FaceCoreAsymptotics`.

None of these steps is classified as WA07-H research.
