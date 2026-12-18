# FDSN_OZDI_TRANSFER — P-functional transfer to numerical odd-zeta independence

Status: B-Tier research target; open.  
Branch: main.  
Parent foundations: FDSP2_HYPERTRANSCENDENCE and FDSN_ARITHMETICS.  
Terminal consumer: OZDI.Statement.  
Active RH input candidate: classical RH only. Broader RH-family inputs remain dormant unless a coefficient adapter uses them. The former custom CX_01 admission is not required.

## Objective

Derive

  AlgebraicIndependent ℚ
    (fun (k,m) : ℕ × ℕ => iteratedDeriv m riemannZeta (2*k+3))

through the existing FDSP2/FDSN arithmetic foundation and the canonical
OZDI P-functional receiver. The index k starts at zero, giving
ζ(3), ζ(5), ζ(7), ... .

## Active proof spine

The structural receiver is now prepared as OZDI iff P-functional annihilation. The coefficient witness is a natural index from S02b, not necessarily a prime; every positive integer square is a P-functional pole. See [Spine/ON_PAPER_EQUIVALENCE_DERIVATION.md](Spine/ON_PAPER_EQUIVALENCE_DERIVATION.md).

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
4. **P-functional annihilation.** The natural-index boundary limit
   and coefficient recovery give OZDI iff FunctionalAnnihilation.
5. **Classical RH transfer.** Prove CLASSICAL_RH -> FunctionalAnnihilation.
   This relation-sensitive analytic theorem remains open.

## On-paper equivalence derivation

The structural theorem is OZDI iff P-functional annihilation. Its proof uses minimal-degree gradient nonvanishing, the existing natural-index coefficient separation, ℓ¹ summability, and the exact square-boundary limit. The RH-dependent theorem remains CLASSICAL_RH -> PFA. Full FDSN_ARITHMETICS is not identified with numerical OZDI. See [Spine/ON_PAPER_EQUIVALENCE_DERIVATION.md](Spine/ON_PAPER_EQUIVALENCE_DERIVATION.md).

## Conditional equivalence and Lean endpoint map

The on-paper structural equivalence is OZDI iff P-functional annihilation. The safe conditional target is classical RH implies OZDI. The proposed biconditional with FDSN_OZDI_TRANSFER is valid only when that name denotes the target-specific transfer package, not the full generic FDSN_ARITHMETICS endpoint. The anchored source/module map and proof obligations are recorded in [FDSN_OZDI_TRANSFER_B-TIER.txt](FDSN_OZDI_TRANSFER_B-TIER.txt).

## Minimal RH input policy

Only classical Riemann Hypothesis is retained as the active RH-type CX candidate, because the current analytic adapter is the completed Riemann zeta function. The coefficient-separation witness is natural-indexed, not prime-indexed. Dirichlet GRH, nontrivial Dedekind extensions, Hecke GRH, automorphic GRH, zero-density, pair-correlation and function-field RH are dormant until an explicit coefficient adapter uses them. See [Spine/RH_INPUT_MINIMIZATION.md](Spine/RH_INPUT_MINIMIZATION.md). The existing all-field Dedekind RH library remains available as an optional provenance route to classical RH, but is not a required dependency of this target.


## FDSN prime-derivation bridge

The new opt-in [FDSN_OZDI_PRIME_LIFT](../FDSN_OZDI_PRIME_LIFT/README.md) package identifies the OZDI coefficient with the FDSN derivation value: D_p(G_P)(1)=b_P(p-1). Its B-Tier record maps the exact FDSN and OZDI source endpoints. The prime-row independence proof remains WX; the existing native-compiled OZDI structural equivalence is unchanged.

## PreLean package

An opt-in PreLean source package is assembled under [PreLean](PreLean/README.md). It composes the existing S01/S02a/S02b/S04c/S04d/R05 candidates into the structural equivalence and exposes the explicit RHToPFA provider interface. The package is registered as an opt-in library in BKQRH_OZI/lakefile.toml; defaultTargets is unchanged. Status: PREPARED_UNCOMPILED. See [PRELEAN_AUDIT.md](PreLean/PRELEAN_AUDIT.md).

## PNT-DAI conditional side route

The relation-sensitive PNT-DAI receiver is maintained as a separate conditional route in [DAI/PNT_DAI_OZDI_CONDITIONAL_CLOSURE_B-TIER.txt](../../DAI/PNT_DAI_OZDI_CONDITIONAL_CLOSURE_B-TIER.txt). Its common P-functional / Mangoldt-HVR / S05 pole-residue attachment is documented in [DAI/PNT_DAI_P_ADMISSION_GP_HVR_MERGED_SPINE.md](../../DAI/PNT_DAI_P_ADMISSION_GP_HVR_MERGED_SPINE.md). Do not merge this with the active classical-RH-to-PFA route: CX_PNT_DAI is the relation-sensitive annihilation condition itself, source-claimed equivalent to OZDI for canonical moment data. The historical generic conditional receiver has a native pass under explicit assumptions; the newer Joint* single-CX route is source-present but not natively verified. Deriving CX_PNT_DAI from classical RH/PNT or identifying the canonical Mangoldt moments with the external AHVR zero-counting source remains open.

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

The PreLean source is registered in the BKQRH_OZI package and reuses its existing CX_01_OZDI library. No FDSN_ARITHMETICS or The_end_of_rh package dependency was added. No Lean execution was performed.

## Retired route

Dual Hermite–Biehler / DualWeakHB has been removed from the active
proof architecture. Historical R06/RR files are retained for audit
only and are not dependencies of this target.

Remaining WX endpoints: 1
