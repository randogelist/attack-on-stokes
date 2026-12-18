# Reduced P-functional receiver — direct rigidity route

Target: FDSN_OZDI_TRANSFER.  
Status: active B-Tier receiver specification.  
Dual Hermite–Biehler: removed from active architecture.

## 1. Canonical functional

Reuse the existing definition in
BKQRH_OZI/CX_01_OZDI/Spine/S03_LocalFunctional.lean:

  H_P(z)=Σ_(n≥0) b_P(n)/(1-z/(n+1)^2).

The coefficient sequence is defined in S02_DirichletGradient.lean.
Do not duplicate either definition in FDSN_OZDI_TRANSFER.

At z=(N+1)^2,

  Res H_P = -(N+1)^2 b_P(N).

Therefore H_P≡0 iff every b_P(N)=0, assuming the established
normal convergence away from the square poles.

## 2. Arithmetic contradiction supplied by FDSN

A minimal nonzero numerical relation has a nonzero evaluated gradient.
For the finite family

  q_(k,m)(r)=(-log r)^m/r^(2k+3),

the least-k/largest-m argument proves prime-coordinate linear
independence. Hence some prime p satisfies

  b_P(p-1) != 0.

Thus H_P has a genuine pole at z=p² and cannot be identically zero.

The generic FDSN prime criterion may be used after an explicit
specialization to q_(k,m). The existing FDSP2 twistedRow theorem is
not silently identified with this family.

## 3. Minimal analytic receiver

The active receiver is FunctionalRigidity:

  Relation(P) -> H_P is constant on the upper half-plane.

If b_P is ℓ¹, then along z=iR dominated convergence gives

  H_P(iR) -> 0 as R -> infinity,

because each kernel tends to zero and has modulus at most one.
Consequently the constant is zero, so FunctionalAnnihilation follows.

An alternative weaker receiver is pointwise boundary boundedness:

  H_P((N+1)^2+i y)=O_(P,N)(1), y↓0,

for every N. The quantitative S04c/S04d boundary estimate gives

  lim_(y↓0) y H_P((N+1)^2+i y)
    = i (N+1)^2 b_P(N).

Boundedness forces b_P(N)=0 for all N. This contradicts the FDSN
prime witness.

## 4. Dedekind RH adapter

The formal CX input is
TheEndOfRH.ResearchAxioms.RE_DEDEKIND_RH :
TheEndOfRH.ALL_FIELD_DEDEKIND_RH.

Two possible adapters remain:
- K=Q explicit-formula prime-power estimates, converted into a
  P-dependent boundary bound;
- completed Dedekind zeta functional equation and Hadamard data,
  converted into a direct bound for H_P.

Neither implication has been proved. Dedekind RH alone is not being
identified with FunctionalRigidity or BoundaryBounded.

## 5. Explicitly retired

The Dual Hermite–Biehler / DualWeakHB route is removed. The historical
R06/RR source files may remain for audit, but must not be imported,
extended, or treated as active dependencies of FDSN_OZDI_TRANSFER.

Remaining WX endpoints: 1
