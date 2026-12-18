# P-functional receiver for FDSN_OZDI_TRANSFER

Target: FDSN_OZDI_TRANSFER.  
Mode: B-Tier.  
Role: central OZDI contradiction functional.  
Conjectural inputs: literature-established CX inputs may be considered,
but no custom admission equivalent to OZDI may be assumed.

## 1. Minimal-relation input

Let

  jet(k,m)=ζ^(m)(2k+3),

and suppose the numerical evaluation map has a nonzero polynomial
relation. Choose a nonzero relation P of least total degree. In
characteristic zero, some evaluated partial derivative is nonzero:
there exists i such that

  a_i = (∂_i P)(jet) != 0.

The finite gradient support gives the Dirichlet-gradient coefficients

  b_P(n)=Σ_i a_i (-log(n+1))^(i.2)/(n+1)^(2*i.1+3).

The sequence is absolutely summable by log-power comparison with a
quadratic p-series. The prime-vector separation argument gives at
least one n with b_P(n) != 0 whenever the evaluated gradient is
nonzero.

## 2. The P-functional

Define

  H_P(z)=Σ_(n>=0) b_P(n)/(1-z/(n+1)^2).

For z away from the positive integer squares this series converges
normally on compact subsets, since b_P is ℓ¹ and the denominator is
uniformly bounded away from zero on compact sets avoiding the poles.

At z=N², the n=N-1 term has a simple pole. Its residue is

  Res_(z=N²) H_P(z) = -N² b_P(N-1).

The remaining terms are holomorphic in a sufficiently small
neighborhood of N² after removing that one summand. Hence the
coefficient b_P(N-1) is exactly the pole residue, not merely an
asymptotic proxy.

## 3. Boundary recovery

A weaker sufficient condition than global functional rigidity is
pointwise local boundedness:

  for every N>=1 there are C_N, ε_N>0 such that
  |H_P(N²+iy)| <= C_N for 0<y<ε_N.

Then y H_P(N²+iy) -> 0. Isolating the pole term gives

  lim_(y↓0) y H_P(N²+iy) = i N² b_P(N-1).

Therefore b_P(N-1)=0 for every N. This contradicts the nonzero
coefficient supplied by the minimal gradient and prime separation.
Thus P cannot exist, and OZDI follows.

The same conclusion follows from the quantitative boundary estimate
when b_P is ℓ¹:

  |y H_P(N²+iy)-iN²b_P(N-1)|
    <= y (N+1) Σ_n |b_P(n)|

(up to the harmless indexing convention; the exact indexed estimate
must be matched to the chosen definition of b_P).

## 4. Functional rigidity is stronger than needed

The earlier condition

  H_P(z)=H_P(i) for every Im(z)>0

implies local boundedness, but is much stronger. For the OZDI
contradiction, it is enough to establish local boundedness at each
positive-square boundary point, or directly establish that the
corresponding residues vanish.

This is the preferred minimal receiver interface:

  P_RELATION_BOUNDARY_ADMISSION:
    Relation(P) -> ∀ N, LocalBoundedAtSquare(H_P,N).

It is a sufficient condition, not an established literature theorem.
Do not assume it merely by naming it a CX.

## 5. A genuine literature theorem that can be used after admission

The classical Herglotz–Nevanlinna representation theorem states that
a holomorphic function mapping the upper half-plane into itself has
a representation

  H(z)=a+bz+∫_R (1/(t-z)-t/(1+t²)) dμ(t),

with a real, b>=0, and a positive measure μ satisfying the standard
integrability condition. Its atoms correspond to real-axis poles and
their residues have a fixed sign convention.

This theorem is unconditional and can be used if one independently
proves that H_P (or a specified normalization of it) is a
Herglotz–Nevanlinna function. But for general minimal polynomial
relations the coefficients b_P(n) are signed/complex combinations;
no Herglotz property is currently established. The representation
theorem cannot be used to manufacture that property.

Similarly, the Hermite–Biehler theorem can be used if the relevant
entire function pair is shown to satisfy its hypotheses. The required
zero-location/real-symmetry conditions must be proved for the actual
P-functional construction.

## 6. What standard RH / Dedekind RH can and cannot contribute

Classical RH or Dedekind RH may provide estimates for prime sums and
tails in the coefficient construction. But the boundary poles of H_P
are located at the explicit squares N², with residues exactly
-N² b_P(N-1). The residue identity is independent of RH.

RH does not, by itself, imply local boundedness at these poles. In
fact, if b_P(N-1) != 0, the pole is genuine and H_P is unbounded
along the vertical approach. Therefore any CX assumption that directly
asserts local boundedness for every relation would already rule out
the nonzero gradient and is effectively an OZDI-strength admission.
It must not be presented as a routine consequence of RH.

A legitimate RH-based route would have to prove a concrete intermediate
estimate on the prime-power coefficients which, together with the
P-functional identity, yields the boundary admission without assuming
the conclusion. No such estimate is currently available.

## 7. Preferred conditional architecture

Let CX be an independently stated, literature-grounded hypothesis.
The correct proof obligation is to derive

  CX -> P_RELATION_BOUNDARY_ADMISSION

using a named theorem whose hypotheses are checked for H_P. Then:

  minimal relation
    -> nonzero evaluated gradient
    -> nonzero prime/Dirichlet coefficient
    -> P-functional has a genuine square pole
    -> CX boundary admission says it is locally bounded
    -> residue must vanish
    -> contradiction
    -> OZDI.

If CX only gives RH-style zero locations for ζ or ζ_K, the missing
adapter remains explicit. Do not silently identify RH with
P_RELATION_BOUNDARY_ADMISSION.

## 8. Current status

On paper:
- minimal relation / nonzero gradient mechanism;
- absolute summability candidate;
- prime-coordinate coefficient separation;
- P-functional meromorphic structure;
- exact square-pole residue recovery;
- local boundedness as a sufficient receiver.

Open:
- identify a genuine literature CX whose verified consequences imply
  the required P-functional boundary admission;
- or derive that admission from FDSP2/FDSN without a conjectural input.

No OZDI proof, no RH implication, and no endpoint promotion is claimed.
