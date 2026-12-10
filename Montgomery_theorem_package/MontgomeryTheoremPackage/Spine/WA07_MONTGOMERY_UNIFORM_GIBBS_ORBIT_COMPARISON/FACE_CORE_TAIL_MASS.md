# WA07-F — stretched-log core tail mass

Status: theoremic B-Tier derivation from the existing Montgomery zero-mass asymptotic.

## 1. Existing zero-mass theorem

The project already records

  A(V)=2 sum_(0<gamma<=V) m_gamma/gamma
      =(log V)^2/(2*pi)+O(log V),

with analytic multiplicity m_gamma. This is `MONTGOMERY_ZERO_MASS_CONSTANT` /
Li_79 and is a theoremic bridge, not an open Montgomery input.

## 2. Fejer tail domination

The positive-face weight is

  w_T(gamma)=2 m_gamma (1-gamma/T)/gamma

for 0<gamma<=T. Hence

  0 <= w_T(gamma) <= 2 m_gamma/gamma.

For the stretched-log core

  U=T exp(-sqrt(log T)),

the discarded mass therefore satisfies

  M_tail(T)
    <= A(T)-A(U).

## 3. Asymptotic difference

Since

  log U = log T - sqrt(log T),

we have

  (log T)^2-(log U)^2
    = 2(log T)^(3/2)-log T.

Therefore

  A(T)-A(U)
    = O((log T)^(3/2)).

In particular

  M_tail(T)/(log T)^2 -> 0.

This is exactly `FaceCoreTailMassNegligible` after the harmless protected
`faceLogScale = 1+|log T|` normalization.

## 4. Consequence

The face receiver now has no analytical tail conjecture:

  core phase defect = o(log^2 T)
  + theoremic tail mass = o(log^2 T)
  + faceCoreToFullDefectBridge
  -> full phase defect = o(log^2 T).

The only arithmetic face input left is the core small-divisor law, plus a
generic quantitative Kronecker theorem-port.

## 5. Formalization task

A Lean port should expose the existing reciprocal-zero mass asymptotic on the
literal `ZetaCriticalZeroUpToHeight` carrier, prove the monotone Fejer-weight
domination, and instantiate the displayed difference estimate.

No new number-theory conjecture is introduced by this port.
