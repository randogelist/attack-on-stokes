# Single-prime P-functional receiver: minimal analytic obligation

Target: FDSN_OZDI_TRANSFER.  
Mode: B-Tier.  
Status: sharpened reduction; no closure claimed.  
Dual Hermite–Biehler: retired.

## 1. Arithmetic input

Assume a minimal nonzero polynomial relation P at the odd-zeta jet.
Its evaluated gradient vector is nonzero. For the finite family

  q_(k,m)(r)=(-log r)^m/r^(2*k+3),

the least-k/largest-m asymptotic argument gives a prime p such that

  b_P(p-1)=Σ_(k,m) gradient(P,(k,m)) q_(k,m)(p) != 0.

This is the sole arithmetic witness needed.

## 2. One pole only

The canonical functional is

  H_P(z)=Σ_(n≥0) b_P(n)/(1-z/(n+1)^2).

At z=p² its residue is

  Res_(z=p²) H_P(z) = -p² b_P(p-1) != 0.

There is no need to study every square. The single detecting prime
already supplies a genuine pole.

## 3. Minimal receiver

The weakest direct contradiction interface is the P-dependent
single-prime boundary boundedness statement:

  SINGLE_PRIME_BOUNDARY(P,p):
    H_P(p²+i y)=O_(P,p)(1) as y↓0,

where p is any prime selected by the nonzero-gradient witness.

The exact scaled limit is

  lim_(y↓0) y H_P(p²+i y) = i p² b_P(p-1).

The boundedness assumption makes the left side zero, contradicting
b_P(p-1) != 0.

Thus the active proof needs only one boundary estimate at one
gradient-detecting prime, not:
- global constancy of H_P;
- functional annihilation at every z;
- boundedness at every positive square;
- any Hermite–Biehler or dual-HB property.

## 4. Important logical status

SINGLE_PRIME_BOUNDARY is still a P-dependent analytic admission. It
cannot be treated as an ordinary consequence of RH merely because RH
controls zeta zeros. The P-functional has an artificial pole whose
residue is exactly the coefficient FDSN proves nonzero.

Any theorem deriving SINGLE_PRIME_BOUNDARY from Dedekind RH plus the
relation P would immediately prove OZDI by the preceding two lines.
That is the precise conditional theorem we would need; the hard
content has not disappeared.

The gain is localization: a proposed analytic adapter no longer has
to control the entire P-functional or all its poles. It must control
only the single square selected by the finite prime witness.

## 5. Relation to the stronger receivers

Under coefficient summability, global FunctionalRigidity implies
FunctionalAnnihilation by dominated convergence along z=iR.
FunctionalAnnihilation implies boundary boundedness at every square.
All-square BoundaryBounded also implies SINGLE_PRIME_BOUNDARY.

These are stronger interfaces. The single-prime receiver is the
minimal one for the FDSN contradiction.

## 6. Dedekind RH entrypoint

The permitted CX is the existing opt-in premise

  TheEndOfRH.ResearchAxioms.RE_DEDEKIND_RH :
    TheEndOfRH.ALL_FIELD_DEDEKIND_RH.

Possible use:
1. specialize to K=Q and use the classical RH consequence in an
   explicit-formula estimate for the prime-power expansion of b_P;
2. alternatively, recover completed Dedekind zeta theory and seek a
   direct estimate for the P-functional boundary kernel.

The exact target of either route is now only
SINGLE_PRIME_BOUNDARY(P,p), with p supplied by FDSN.

No current literature theorem is known from the pulled sources that
gives this P-dependent estimate. Standard RH prime-counting upper
bounds do not by themselves remove a nonzero artificial residue.

## 7. Active dependency spine

minimal relation P
  -> nonzero evaluated gradient
  -> FDSN prime separation
  -> choose detecting prime p with b_P(p-1) != 0
  -> nonzero residue at p²
  -> [Dedekind RH + explicit single-prime analytic adapter]
  -> SINGLE_PRIME_BOUNDARY(P,p)
  -> contradiction
  -> OZDI.

## 8. Evidence

The finite prime-separation argument is established on paper.
The canonical P-functional and its residue/boundary-kernel estimates
are existing candidate source in S00–S04d. Current FDSN native
verification remains UNKNOWN according to PRELEAN_AUDIT.md.
No cross-package Lake import, compilation, or worker submission was
performed.

Remaining WX endpoints: 1
