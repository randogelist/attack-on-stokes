# Pulled-source reduction: P-functional × FDSN_ARITHMETICS × Dedekind RH

Target: FDSN_OZDI_TRANSFER.  
Branch: main.  
Mode: B-Tier.  
Status: source reconciliation and reduced theorem interfaces.  
CX policy: literature conjectures may be explicit assumptions; no
P-dependent receiver may be introduced as an independent CX.

## 1. Pulled canonical P-functional source

The canonical functional is already defined in
BKQRH_OZI/CX_01_OZDI/Spine/S03_LocalFunctional.lean:

  PFunctional(p,z) :=
    Σ' n : ℕ, coefficient(p,n) /
      (1-z/((n:ℂ)+1)^2).

The polynomial and numerical evaluation are defined in S00_Native:

  Index := ℕ × ℕ
  Poly := MvPolynomial Index ℚ
  evalP := MvPolynomial.aeval OZDI.jet
  Relation(p) := evalP p = 0
  gradient(p,i) := evalP (MvPolynomial.pderiv i p).

The coefficient is defined in S02_DirichletGradient:

  coefficient(p,n) :=
    Σ i∈p.vars,
      gradient(p,i) *
      (-log((n:ℝ)+1))^(i.2) / ((n:ℂ)+1)^(2*i.1+3).

Do not duplicate these definitions in FDSN_OZDI_TRANSFER. Import/reuse
the canonical OZDI definitions after the package dependency is arranged.

## 2. Exact residue and zero criterion

For fixed N, isolate the n=N term in PFunctional. Its denominator is

  1-z/(N+1)^2,

so

  Res_(z=(N+1)^2) PFunctional(p,z)
    = -(N+1)^2 * coefficient(p,N).

The other terms are holomorphic in a neighborhood of that pole,
using the summability and local-normal-convergence estimates already
under development in S02a/S04c.

Therefore:

  PFunctional(p,·) ≡ 0
    iff coefficient(p,n)=0 for every n.

The forward implication is residue extraction; the reverse implication
is termwise zero. This is the exact zeroness receiver.

The historical R48 checkpoint records the intended equivalence
FunctionalAnnihilation ↔ OZDI.Statement. It is an uncompiled candidate,
not a verified theorem. The current R05 layer remains a source candidate until an exact
worker-bound native result is tied to its current source commit. The
R06/RR dual-HB branch is retired from active use.

## 3. FDSN arithmetic entrypoint — exact scope

Package: Irrationality-operator.  
Lake library: FdsnArithmetics.  
Import: FDSN_ARITHMETICS.main.

Relevant declarations:
- FDSN_ARITHMETICS_PRIME_DERIVATION
- primeDerivation_leibniz
- primeDerivation_extract
- FDSN_ARITHMETICS_PRIME_CRITERION
- FDSN_ARITHMETICS_FDSP2_PRIME_ROWS
- FDSN_ARITHMETICS_FDSP2_ROW_ALGEBRAIC_INDEPENDENCE
- FDSN_ARITHMETICS_FDSP2_GERMS.

For the OZDI coefficient, define
q_(k,m)(r)=(-log r)^m/r^(2*k+3). Then

  coefficient(p,r-1)=Σ_(k,m) gradient(p,(k,m))*q_(k,m)(r).

A minimal nonzero relation has at least one nonzero evaluated
gradient coordinate. Finite prime asymptotic separation then yields
a prime r with coefficient(p,r-1)≠0. Hence PFunctional has a genuine
square pole and is not identically zero.

This is the required arithmetic obstruction.

**Scope correction:** the current FDSN_ARITHMETICS_FDSP2_PRIME_ROWS
theorem is about the FDSP2 twistedRow family, not automatically the
q-family. A specialization theorem matching the two families has not
been provided. The elementary finite prime-separation proof in the
OZDI source is the direct route unless/until that specialization is
proved.

**Evidence correction:** FDSN_ARITHMETICS/PRELEAN_AUDIT.md says
Native execution: NOT PERFORMED, and says the parent native receipt
is unreconciled/UNKNOWN. The higher-level Irrationality-operator
README's historical request-bound native work pass statement
conflicts with this more specific audit. For the current source
revision, native verification is UNKNOWN; do not cite FDSN as a
verified native work pass until the exact request/source receipt is
reconciled.

## 4. Dedekind RH entrypoint — exact premise and limitation

Package: The_end_of_rh.  
Lake library: DedekindRHResearch.  
Import: DedekindRHResearch.

Research axiom:

  TheEndOfRH.ResearchAxioms.RE_DEDEKIND_RH :
    TheEndOfRH.ALL_FIELD_DEDEKIND_RH.

The endpoint is a literal all-number-field Dedekind RH research
assumption, not a proof of the conjecture. Its source-bound native
work pass compiles the axiom-relative root; it does not prove RH or
certify every transitive provider.

The local DedekindContinuation structure currently supplies:
- a complex-valued continuation;
- differentiability off s=1;
- agreement with Mathlib's Dedekind zeta on the real half-plane
  Re(s)>1;
- the critical-strip zero-line law.

This local formal interface does not itself package a completed
Dedekind xi function, its functional equation, order/growth bounds,
Hadamard product, or an explicit formula. Those require additional
classical analytic theorems and explicit normalization adapters.

## 5. The reduced analytic receiver

The arithmetic side proves, under a hypothetical minimal relation,

  ∃ N, coefficient(p,N) ≠ 0
  => PFunctional(p,·) is not identically zero.

To contradict this, it is enough to derive either:

A. Strong zero receiver:
   Relation(p) -> ∀ z with Im(z)>0,
     PFunctional(p,z)=0.

B. Weaker boundary receiver:
   Relation(p) -> for every N, PFunctional(p,(N+1)^2+i y)
     is bounded as y↓0.

B implies all coefficients vanish through the exact scaled boundary
limit. A is the historical R48 functional-annihilation formulation.

The receiver itself is not a literature CX. It is the theorem to be
derived from Dedekind RH plus a concrete analytic adapter, or from an
unconditional FDSN/FDSP2 analytic theorem.

## 6. What can be reduced from Dedekind RH

Two adapters are mathematically conceivable but neither is yet proved.

### 6A. Explicit-formula adapter

Need an exact expression for a transform of the coefficient sequence
of PFunctional in terms of Dedekind prime-ideal sums and zero terms.
Then Dedekind RH can estimate the zero contribution.

But the P-dependent coefficient sequence is a signed finite sum of
log-power Dirichlet rows; it is not automatically an ideal-counting
sequence or a multiplicative Euler product. The adapter must preserve
the exact coefficient at every square pole and produce a bound strong
enough for the boundary receiver.

A generic RH error estimate for ψ_K(x) is insufficient by itself:
it is an upper bound on a prime-counting error, not a lower bound or
noncancellation theorem for arbitrary signed polynomial gradients.

### 6B. Completed-zeta direct-estimate adapter

One could form the completed Dedekind zeta function from the analytic
continuation, functional equation, gamma factor and conductor
normalization. Under Dedekind RH its nontrivial zeros lie on the
critical line. The objective is to use the resulting Hadamard or
explicit zero representation to derive a direct estimate for
PFunctional near z=(N+1)^2, uniformly in the required boundary limit.

The estimate must preserve the artificial square-pole residue
identity. A completed Dedekind xi function does not share the zeros
of S(z)=sin(π√z)/(π√z), so it cannot replace the sine factor without
a new residue identity. No direct estimate of the required strength
has yet been derived.

Dual Hermite–Biehler is removed from this project route. No
P-dependent pair of weak reflection inequalities is required.

## 7. Minimal dependency spine

  minimal relation p
      |
      v
  nonzero evaluated gradient
      |
      v
  FDSN / finite prime separation
      |
      v
  nonzero coefficient(p,N)
      |
      v
  PFunctional has nonzero residue at (N+1)^2
      |
      v
  [Dedekind RH + proved explicit-formula or completed-zeta adapter]
      |
      v
  P-functional zero or boundary-bounded receiver
      |
      v
  all coefficients vanish
      |
      v
  contradiction -> OZDI.

The only active WX is the analytic adapter/receiver. FDSN's
specialization and source verification are supporting implementation
obligations, not a second conceptual endpoint.

## 8. Immediate actions

1. Preserve S00–S04d and R05 as the canonical P-functional source; R06/RR dual-HB files are audit-only.
2. Keep FDSN's q-family matching as an explicit specialization lemma;
   do not overstate the current FDSP2 twisted-row theorem.
3. Pull the full completed Dedekind zeta package only if it includes
   functional equation, gamma/conductor normalization and zero
   representation; the current DedekindContinuation structure alone
   is insufficient for de Branges.
4. Test the explicit-formula adapter against the exact b_P coefficients
   before adding any RH import.
5. Do not edit either Lake file until the cross-package dependency
   strategy is settled. No Lean compilation or worker submission is
   performed by this B-Tier reduction.

Remaining WX endpoints: 1
