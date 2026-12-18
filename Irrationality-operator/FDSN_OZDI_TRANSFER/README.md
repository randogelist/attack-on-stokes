# FDSN_OZDI_TRANSFER — prime-witness transfer to numerical odd-zeta independence

Status: B-Tier research target; open.  
Branch: main.  
Parent foundations: FDSP2_HYPERTRANSCENDENCE and FDSN_ARITHMETICS.  
Terminal consumer: OZDI.Statement.  
CX policy: established literature conjectures, including Dedekind RH, may
be explicit inputs. The former custom CX_01 admission is not required.

## Objective

Derive

  AlgebraicIndependent ℚ
    (fun (k,m) : ℕ × ℕ => iteratedDeriv m riemannZeta (2*k+3))

through the existing FDSP2/FDSN arithmetic foundation and the canonical
OZDI P-functional receiver. The index k starts at zero, giving
ζ(3), ζ(5), ζ(7), ... .

## Active proof spine

The analytic receiver is localized to one FDSN-detecting prime; see [Spine/SINGLE_PRIME_RECEIVER.md](Spine/SINGLE_PRIME_RECEIVER.md). Global FunctionalRigidity and all-square boundary boundedness are stronger than necessary.

1. **Minimal relation and gradient.** Assume a nonzero polynomial
   relation P of least total degree. Characteristic zero gives a
   nonzero evaluated partial derivative.
2. **OZDI coefficient witness.** The existing S02b separation_derived
   gives a natural index n with b_P(n)≠0 by a least-k/largest-m
   leading-term argument. A prime restriction is unnecessary because
   the P-functional has a pole at every positive integer square.
3. **Canonical P-functional.** Reuse
   BKQRH_OZI/CX_01_OZDI/Spine/S03_LocalFunctional.lean:
   H_P(z)=Σ_(n≥0)b_P(n)/(1-z/(n+1)^2).
   Its residue at z=(N+1)^2 is -(N+1)^2 b_P(N).
4. **Direct analytic receiver.** Prove FunctionalRigidity or the weaker
   BoundaryBounded property for every hypothetical numerical relation.
   With coefficient summability, FunctionalRigidity implies
   FunctionalAnnihilation by dominated convergence along z=iR.
   BoundaryBounded also forces every coefficient to vanish by the
   S04c/S04d residue-recovery estimate.
5. **Dedekind RH adapter.** The opt-in premise
   TheEndOfRH.ResearchAxioms.RE_DEDEKIND_RH may supply prime-power
   estimates or completed-zeta zero information, but a separate
   theorem must connect those consequences to the P-functional
   receiver. No such adapter is currently proved.

## On-paper equivalence derivation

The structural theorem is OZDI iff P-functional annihilation. Its proof uses minimal-degree gradient nonvanishing, the existing natural-index coefficient separation, ℓ¹ summability, and the exact square-boundary limit. The RH-dependent theorem remains CLASSICAL_RH -> PFA. Full FDSN_ARITHMETICS is not identified with numerical OZDI. See [Spine/ON_PAPER_EQUIVALENCE_DERIVATION.md](Spine/ON_PAPER_EQUIVALENCE_DERIVATION.md).

## Conditional equivalence and Lean endpoint map

The on-paper structural equivalence is OZDI iff P-functional annihilation. The safe conditional target is classical RH implies OZDI. The proposed biconditional with FDSN_OZDI_TRANSFER is valid only when that name denotes the target-specific transfer package, not the full generic FDSN_ARITHMETICS endpoint. The anchored source/module map and proof obligations are recorded in [FDSN_OZDI_TRANSFER_B-TIER.txt](FDSN_OZDI_TRANSFER_B-TIER.txt).

## Minimal RH input policy

Only classical Riemann Hypothesis is retained as the active RH-type CX candidate, because the current coefficients use only rational-prime rows and derivatives of ζ_Q. Dirichlet GRH, nontrivial Dedekind extensions, Hecke GRH, automorphic GRH, zero-density, pair-correlation and function-field RH are dormant until an explicit coefficient adapter uses them. See [Spine/RH_INPUT_MINIMIZATION.md](Spine/RH_INPUT_MINIMIZATION.md). The existing all-field Dedekind RH library remains available as an optional provenance route to classical RH, but is not a required dependency of this target.

## Canonical source files

- Spine/PULLED_SOURCE_REDUCTION.md — source reconciliation.
- Spine/INTEGRATED_P_FUNCTIONAL_FDSN_DEDEKIND.md — integrated proof.
- Spine/REDUCED_P_FUNCTIONAL_RECEIVER.md — active receiver interface.
- Spine/P_FUNCTIONAL_FDSN_DEDEKIND_ENTRYPOINTS.md — exact imports
  and theorem entrypoints.
- Spine/P_FUNCTIONAL_RECEIVER.md — P-functional residue argument.
- Spine/PRIME_TO_DIRICHLET_GERMS.md — prime independence and germ
  transfer.
- Spine/DEDEKIND_RH_BRIDGE_AUDIT.md — RH adapter requirements.
- Spine/EULER_PRODUCT_ADAPTER.md and
  Spine/PRIME_POWER_BELL_RH_BARRIER.md — Euler and prime-power
  coordinates.
- Spine/HERMITe_BIEHLER_HERGlOTZ_TEST.md — retained historical
  Herglotz/Hermite–Biehler audit; Dual Hermite–Biehler is retired.

## Important scope and evidence notes

The generic FDSN theorem FDSN_ARITHMETICS_PRIME_CRITERION is a parent
arithmetic endpoint, but its existing FDSP2_PRIME_ROWS application
concerns twistedRow. It is not automatically the OZDI coefficient
family. The current OZDI S02b proof gives a natural-index coefficient
witness directly; no prime specialization is needed for the
P-functional residue argument.

FDSN_ARITHMETICS/PRELEAN_AUDIT.md currently reports native execution
NOT PERFORMED and parent evidence UNKNOWN. Treat current FDSN native
verification as UNKNOWN until the exact request-bound receipt is
reconciled.

The Dedekind RH entrypoint is the opt-in The_end_of_rh library
DedekindRHResearch. Its research axiom is an explicit assumption, not
a proof of the conjecture. The current formal DedekindContinuation
interface does not itself include the completed functional equation,
gamma/conductor factors, growth, or Hadamard product.

No cross-package Lake imports or Lean execution were performed in this
B-Tier work. The two package roots remain separate.

## Retired route

Dual Hermite–Biehler / DualWeakHB has been removed from the active
proof architecture. Historical R06/RR files are retained for audit
only and are not dependencies of this target.

Remaining WX endpoints: 1
