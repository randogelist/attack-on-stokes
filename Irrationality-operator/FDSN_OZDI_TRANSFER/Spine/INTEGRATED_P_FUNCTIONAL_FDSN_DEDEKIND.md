# Integrated reduction: FDSN arithmetic witness, P-functional receiver, and Dedekind RH

Target: FDSN_OZDI_TRANSFER.  
Branch: main.  
Mode: B-Tier.  
Status: integrated source-level reduction; no new native verification.  
CX policy: established literature conjectures may be explicit inputs;
the P-dependent receiver itself may not be assumed as a CX.

## 1. Canonical source objects — reuse, do not duplicate

The P-functional source is in BKQRH_OZI/CX_01_OZDI:

- S00_Native.lean: Index, Poly, evalP, Relation, gradient.
- S02_DirichletGradient.lean: coefficient.
- S03_LocalFunctional.lean: PFunctional and FunctionalRigidity.
- S04c_KernelAssembly.lean: square-gap, diagonal and off-diagonal
  boundary-kernel estimates.
- S04d_BoundaryBridge.lean: scaled-functional tsum identification and
  BoundaryEstimateBridge.
- R05_FunctionalAnnihilation.lean: FunctionalAnnihilation and
  annihilation_of_ozdi.
- R06_DualHB.lean: WeakHB and DualWeakHB.
- RR05–RR07: dual cancellation, reflection and real-coefficient route.
- RR08–RR16: native jet reality and sine-factor reflection adapters.

Do not create a second PFunctional in FDSN_OZDI_TRANSFER. Integrate
through imports only after the package boundary is made explicit.

## 2. FunctionalRigidity already reduces to FunctionalAnnihilation

Let b_P(n)=coefficient(P,n), and assume Σ_n |b_P(n)|<∞.
For every R>0,

  |1/(1-iR/(n+1)^2)| <= 1,

and for each fixed n the kernel tends to zero as R→∞. Dominated
convergence therefore gives

  lim_(R→∞) PFunctional(P,iR)=0.

If FunctionalRigidity holds, then for every R>0,

  PFunctional(P,iR)=PFunctional(P,i).

Hence PFunctional(P,i)=0 and PFunctional(P,z)=0 throughout the
upper half-plane. Thus

  Boundary/FunctionalRigidity -> FunctionalAnnihilation.

The converse is immediate. Under the summability and holomorphy
interfaces, the two receiver formulations are equivalent for
relation polynomials. This removes the need to carry both as separate
analytic obligations.

## 3. Dual weak-HB is an exact route to rigidity

The source defines

  reflect(E,z)=star(E(star z)),
  WeakHB(E): ||reflect(E,z)|| <= ||E(z)|| for Im(z)>0,

and

  DualWeakHB(S):
    for every relation P, both
      E_+(z)=S(z)(1+i H_P(z))
      E_-(z)=S(z)(1-i H_P(z))
    satisfy WeakHB.

Assume additionally:
- S is reflection-real: reflect(S,z)=S(z);
- H_P is reflection-real;
- S(z)≠0 for Im(z)>0.

Reflection exchanges E_+ and E_-. The two weak inequalities
therefore give both directions and hence

  |S(z)(1+iH_P(z))|=|S(z)(1-iH_P(z))|.

Cancel |S(z)|. For any w=x+iy,

  |1+iw|²-|1-iw|² = -4y.

Thus Im(H_P(z))=0 throughout the upper half-plane. Since H_P is
holomorphic there, the open mapping theorem implies H_P is constant.
Section 2 then forces that constant to be zero.

Therefore:

  DualWeakHB(S) + reflection + nonvanishing + summability
      -> FunctionalAnnihilation.

This is the cleanest analytic receiver route in the existing source.
The remaining issue is not the cancellation algebra; it is proving
DualWeakHB(S) from an independent CX or unconditional theorem.

## 4. FDSN supplies the nonzero pole witness

For a minimal nonzero relation P, characteristic zero gives a
nonzero evaluated gradient coordinate:

  a_(k,m)=gradient(P,(k,m)).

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

Hence

  nonzero evaluated gradient
    -> exists prime p with b_P(p-1) != 0
    -> PFunctional has a nonzero residue at z=p²
    -> PFunctional is not identically zero.

The generic FDSN theorem FDSN_ARITHMETICS_PRIME_CRITERION can be
instantiated with q_(k,m) only after defining these as
ArithmeticFunction ℂ and proving the prime-vector linear independence.
The existing FDSN_ARITHMETICS_FDSP2_PRIME_ROWS theorem is about
twistedRow, not this q-family; do not identify them without a
specialization theorem. For the residue witness, the direct finite
prime-independence lemma is sufficient; the full algebraic-independence
consequence of the generic criterion is stronger than necessary.

## 5. Dedekind RH: permitted entrypoints

The existing formal CX entrypoint is

  import DedekindRHResearch
  TheEndOfRH.ResearchAxioms.RE_DEDEKIND_RH :
    TheEndOfRH.ALL_FIELD_DEDEKIND_RH.

It is an explicit admitted research premise for all number fields.
It is not a proof of Dedekind RH. Its current Statement.lean interface
provides continuation off s=1, Euler-series agreement for Re(s)>1,
and the critical-strip zero-line property. It does not by itself
provide the completed xi function, functional equation, order,
Hadamard product or de Branges data.

There are two legitimate downstream routes:

### 5A. Explicit-formula route

Specialize K=Q to classical RH and derive estimates for
von Mangoldt/prime-power sums. Then seek an exact transform identity
linking those sums to b_P and the boundary values of H_P.

The required estimate must control the P-dependent resolvent near
every artificial square pole. Standard RH upper bounds for prime
counting errors do not themselves give this. Since the residues are
exactly -(N+1)^2 b_P(N), any boundary boundedness theorem must
eliminate the nonzero prime witness.

### 5B. Completed-zeta / Hermite–Biehler route

First supply the classical completion package:
gamma factor, conductor/discriminant normalization, functional
equation, entire continuation, order/growth and Hadamard product.
Under Dedekind RH, the completed zeros lie on the critical line;
after reparameterization this yields a real-zero entire function.

Then one still needs a proved bridge from that Dedekind entire
function to the P-dependent pair

  S(z)(1+iH_P(z)), S(z)(1-iH_P(z)).

The existing S(z)=sin(π√z)/(π√z) cancels the artificial square poles.
A completed Dedekind xi function does not share those zeros and is
not a drop-in replacement. The adapter must preserve the exact
residue identity.

## 6. The irreducible analytic theorem

The combined proof now has one analytic obligation:

  DEDekind_RH_P_FUNCTIONAL_ADAPTER:
    RE_DEDEKIND_RH
      -> DualWeakHB(S)
  (or directly -> FunctionalRigidity / FunctionalAnnihilation).

This adapter must be proved from named classical results and the
actual completed-zeta structure. It must not be introduced as an axiom.
If it cannot be derived, the Dedekind-RH route remains an analogy,
not a conditional proof.

Once this adapter is proved, the rest is:

  minimal relation
    -> nonzero gradient
    -> FDSN prime witness
    -> nonzero P-functional residue
    -> DualWeakHB -> FunctionalAnnihilation
    -> all residues zero
    -> contradiction
    -> OZDI.

## 7. Evidence and operational status

The FDSN_ARITHMETICS PRELEAN_AUDIT currently states native execution
NOT PERFORMED and parent evidence UNKNOWN pending reconciliation.
Treat its current native status as UNKNOWN despite broader historical
README wording. The source-level prime separation proof is available,
but not a native pass.

The P-functional S00–S04d and R/RR files are candidate source; R48
records the intended equivalence but is uncompiled. The Dedekind RH
root is an admitted research theory, and its prior native work pass
only confirms axiom-relative compilation of that root.

No cross-package Lake import, worker submission, or Lean execution
was performed in this reduction.

## 8. Next concrete work

1. Prove a standalone finite-prime linear-independence theorem for
   q_(k,m) and expose the exact adapter to FDSN's generic criterion.
2. Prove the analytic lemma DualWeakHB -> FunctionalRigidity ->
   FunctionalAnnihilation in the canonical OZDI package, using the
   existing RR reflection and nonvanishing interfaces.
3. Pull the full completed Dedekind xi/functional-equation source
   and identify its exact entire function and zero theorem.
4. Attempt the explicit formula identity for b_P before importing
   DedekindRHResearch into the OZDI package.
5. Only after a concrete adapter is written, add a separate opt-in
   combined Lake target; leave defaults and unrelated targets unchanged.

Remaining WX endpoints: 1
