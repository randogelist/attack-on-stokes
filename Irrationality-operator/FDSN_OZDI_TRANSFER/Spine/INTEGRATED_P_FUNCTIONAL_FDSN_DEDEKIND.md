# Integrated reduction: FDSN arithmetic witness, P-functional receiver, and Dedekind RH

Target: FDSN_OZDI_TRANSFER. Branch: main. Mode: B-Tier.
Status: source-level reduction; no new native verification.
CX policy: established literature conjectures may be explicit inputs;
the P-dependent receiver itself may not be assumed as a CX.

## 1. Canonical source objects — reuse, do not duplicate

The canonical P-functional source is in BKQRH_OZI/CX_01_OZDI:

- S00_Native.lean: Index, Poly, evalP, Relation, gradient.
- S02_DirichletGradient.lean: coefficient.
- S03_LocalFunctional.lean: PFunctional and FunctionalRigidity.
- S04c_KernelAssembly.lean: square-gap, diagonal and off-diagonal
  boundary-kernel estimates.
- S04d_BoundaryBridge.lean: scaled-functional tsum identification and
  BoundaryEstimateBridge.
- R05_FunctionalAnnihilation.lean: FunctionalAnnihilation.

The historical R06/RR dual Hermite–Biehler branch is retired from the
active proof architecture. It is not a premise, target, or required
dependency. Do not extend or import it for this route.

Do not create a second PFunctional in FDSN_OZDI_TRANSFER. Reuse the
canonical definitions after the package boundary is made explicit.

## 2. Reduce the receiver to FunctionalRigidity

For b_P(n)=coefficient(P,n), assume Σ_n |b_P(n)|<∞. Define

  H_P(z)=Σ_(n≥0) b_P(n)/(1-z/(n+1)^2).

For z=iR, each kernel satisfies

  |1/(1-iR/(n+1)^2)| <= 1

and tends to zero as R→∞. Dominated convergence gives

  lim_(R→∞) H_P(iR)=0.

FunctionalRigidity says that for every numerical relation P, H_P(z)
is constant throughout the upper half-plane. Combining constancy with
the limit along iR forces that constant to be zero. Therefore

  FunctionalRigidity -> FunctionalAnnihilation.

The converse is immediate. Under the summability and holomorphy
interfaces, these are equivalent receiver formulations.

This is the active analytic interface. No dual-HB assumptions are
needed.

## 3. FDSN supplies the nonzero pole witness

For a minimal nonzero relation P, characteristic zero gives a
nonzero evaluated gradient coordinate a_(k,m)=gradient(P,(k,m)).

The coefficient is

  b_P(n)=Σ_(k,m) a_(k,m)
            (-log(n+1))^m/(n+1)^(2k+3).

Put q_(k,m)(r)=(-log r)^m/r^(2k+3). Then

  b_P(r-1)=Σ_(k,m) a_(k,m)q_(k,m)(r).

The finite family q_(k,m) is linearly independent on the primes:
choose the least k with a nonzero coefficient and, within that k,
the largest m. After multiplying by p^(2k+3), a nonzero polynomial
in log p remains, while all larger-k terms are
O((log p)^M/p²). Since primes are unbounded, the combination cannot
vanish at every prime.

Hence a nonzero evaluated gradient produces a prime p with
b_P(p-1) != 0, and therefore a nonzero residue of H_P at z=p².

The generic FDSN prime criterion can be instantiated with q_(k,m)
only after defining these as arithmetic functions and proving the
prime-vector hypothesis. The existing FDSP2 prime-row theorem concerns
twistedRow, not this q-family. Direct finite prime separation is
sufficient for the residue witness.

## 4. Dedekind RH: permitted entrypoints

The existing formal CX entrypoint is

  import DedekindRHResearch
  TheEndOfRH.ResearchAxioms.RE_DEDEKIND_RH :
    TheEndOfRH.ALL_FIELD_DEDEKIND_RH.

It is an admitted research premise for all number fields, not a proof
of Dedekind RH. Its current Statement.lean interface provides
continuation off s=1, Euler-series agreement for Re(s)>1, and the
critical-strip zero-line property. It does not itself provide the
completed xi function, functional equation, order, Hadamard product,
or de Branges data.

### 4A. Explicit-formula route

Specialize K=Q to classical RH and derive estimates for
von Mangoldt/prime-power sums. Seek an exact transform identity linking
those sums to b_P and the boundary values of H_P.

The estimate must control the P-dependent resolvent near every
artificial square pole. Standard RH upper bounds for prime-counting
errors do not themselves give this. Since the residues are exactly
-(N+1)^2 b_P(N), any boundary boundedness theorem must eliminate the
nonzero prime witness.

### 4B. Completed-zeta route

First supply the classical completion package: gamma factor,
conductor/discriminant normalization, functional equation, entire
continuation, order/growth and Hadamard product. Under Dedekind RH,
the completed zeros lie on the critical line. Investigate whether
the resulting zero representation gives a direct estimate for H_P
or its boundary values.

The connection must preserve the artificial square-pole residues.
A completed Dedekind xi function does not share the zeros of
S(z)=sin(π√z)/(π√z), so it cannot replace the sine factor without
a new residue identity.

## 5. The single active analytic obligation

The combined proof has one analytic obligation:

  DEDekind_RH_P_FUNCTIONAL_ADAPTER:
    RE_DEDEKIND_RH -> FunctionalRigidity
  (or directly -> BoundaryBounded / FunctionalAnnihilation).

This adapter must be proved from named classical results and the
actual completed-zeta or explicit-formula structure. It must not be
introduced as an axiom. If it cannot be derived, the Dedekind-RH
route remains an analogy, not a conditional proof.

Once this adapter is proved:

  minimal relation
    -> nonzero gradient
    -> FDSN prime witness
    -> nonzero P-functional residue
    -> Dedekind-RH adapter -> FunctionalRigidity
    -> dominated limit -> FunctionalAnnihilation
    -> all residues zero
    -> contradiction
    -> OZDI.

## 6. Evidence and operational status

FDSN_ARITHMETICS/PRELEAN_AUDIT.md states native execution NOT PERFORMED
and parent evidence UNKNOWN pending reconciliation. Treat current
FDSN native verification as UNKNOWN despite broader historical README
wording.

The P-functional S00–S04d and R05 files are candidate source; R48
records the intended equivalence but is uncompiled. The dual-HB R06/RR
branch is explicitly excluded from this target. The Dedekind RH root
is an admitted research theory; its prior native work pass only
confirms axiom-relative compilation of that root.

No cross-package Lake import, worker submission, or Lean execution
was performed in this reduction.

## 7. Immediate work

1. Preserve S00–S04d and R05 as the canonical P-functional source.
2. Finish the explicit FDSN q-family specialization or retain the
   direct finite prime-separation proof.
3. Pull the full completed Dedekind zeta package, including functional
   equation and Hadamard data, or pursue the explicit formula.
4. Derive a direct bound/rigidity theorem for H_P from those inputs.
5. Keep defaults and unrelated targets unchanged; add a combined
   opt-in Lake target only after a concrete adapter is available.

Remaining WX endpoints: 1
