# Attack on YM

A separate research folder inside Attack on Stokes. This source-only setup
does not change the root project goal, MMSM, the workflow pin, or any existing
theorem evidence.

## Current local target

**NSE_YM_QUANTITATIVE_GAP_COLLAPSE** — conditional B-Tier skeleton.

Assume the failure of unforced smooth-data NSE regularity on the three-torus.
Construct a GP-weighted gauge-curvature concentration sequence and investigate
whether it forces the absence of a mass gap in a correctly identified
continuum quantum Yang–Mills theory. Begin with SU(2).

The exact conditional endpoint is:

    AX01 (NSE obstruction)
    + AX02 (physical reversible Markov realization)
    + AX03 (physical observable/event admission)
    + O01 (quantum GP persistence)
    => physical spectral gap Delta_G = 0

The classical occupation measure is not the physical vacuum measure.
A gapless example alone does not disprove existence of an admissible gapped
Yang–Mills theory without an appropriate universality/uniqueness result.

## Entry points

- [B-Tier mathematical skeleton](B-Tier/NSE_YM_QUANTITATIVE_GAP_COLLAPSE_B_TIER.txt) —
  original on-paper derivation, preserved with its original preparation header.
- [Endpoint register](endpoints.json) — explicit dependencies and evidence
  classification.

## Primary open obligation

**NSE_YM_ONE_SIDED_SCALAR_TRANSPORT**: derive, rather than assume, the
one-sided coupling defect estimate in section 10 of the skeleton, together
with physical observable admission and the relative normalization required
for continuum passage. Universal RH is not required for the conditional
scalar implication. It may be investigated as an additional hypothesis.

## Workflow and evidence

Use the parent repository's [agent contract](../AGENTS.md) and
[CI workflow](../CI_WORKFLOW.md). The observed provider revision is
`286f544daf68c3dbb0aba5f3493f105d92157d78`; no provider-pin adoption is made.
The Lean package is prepared at the pinned foundation below. No worker
assignment, CI request, compilation, or kernel audit has been performed.
The scalar implication is a formalization candidate only.
Do not promote this conditional skeleton to an unconditional counterexample.

## Formal receiving spine (prepared, not compiled)

Package: `attack-on-ym` · module/target: `AttackOnYM`.
Lean: `4.33.0`; Mathlib: `db584cd6d46c92f209a44c0f1c829460d327499d`.
The local dependency on PriorityBase/CanonicalIdentities reuses the literal
native NSE_B statement and its canonical Galerkin definitions. Dependency
resolution and type checking await an explicitly assigned native E worker.

- [NSEObstruction.lean](AttackOnYM/NSEObstruction.lean): literal
  `NSE_B_T3`, fixed obstructed datum and canonical squared-enstrophy action.
- [Axioms.lean](AttackOnYM/Axioms.lean): the sole newly declared research axiom,
  `AttackOnYM.AX_NSE_B_T3_OBSTRUCTION : ¬ NSE_B_T3`. This is the expressly
  selected hypothesis, not a verified counterexample.
- [YMInterface.lean](AttackOnYM/YMInterface.lean): actual typed Hilbert transfer,
  equilibrium probability and indicator-correlation interface. AX02 is an
  explicit receiving parameter, not an asserted existence theorem.
- [GPTransfer.lean](AttackOnYM/GPTransfer.lean): AX03 event/scale admission,
  B05 escape readout, O01 conditional quantum persistence and scalar lemmas.
- [AttackOnYM.lean](AttackOnYM.lean): the conditional capstone, both with
  the NSE obstruction supplied as a binder and with the declared axiom.

Physical continuum identification is still a separate obligation. The
abstract GP observable record does not establish that its entries coincide
with the actual renormalized gauge curvature. B01 and B05 are explicitly
unformalized analytic providers; O01 is the open physical estimate.
The capstone concludes absence of a positive spectral gap for the supplied
physical realization, not nonexistence of all gapped Yang–Mills theories.
No file in the parent research spine imports the new axiom by this setup.

## Obligation reduction (prepared, not compiled)

- [NSEFourierman.lean](AttackOnYM/NSEFourierman.lean): native cofinal
  reduction of the Fourierman divergence premise.
- [EscapeReadout.lean](AttackOnYM/EscapeReadout.lean): joint-law proof of
  the escape estimate.
- [ReducedCapstone.lean](AttackOnYM/ReducedCapstone.lean): selected-witness
  receiving theorem with normalized physical persistence.
- [Reduction and independence test](B-Tier/OBLIGATION_REDUCTION.md).

The original capstone at 8446ba6 passed the
[native work check](https://github.com/randogelist/test/actions/runs/47583610105/job/145873518292).
The reduced candidate has not been compiled or axiom-audited.

## Canonical GP frontier (prepared, not compiled)

- [CanonicalGPScales.lean](AttackOnYM/CanonicalGPScales.lean): derive positive
  initial energy and choose both scale sequences directly from the native
  Fourierman action; no scale-selection provider.
- [GPFrontier.lean](AttackOnYM/GPFrontier.lean): cofinal normalized joint
  deficit receiving theorem, without eventual event-mass or quadratic
  persistence assumptions.
- [CANONICAL_GP_FRONTIER.md](B-Tier/CANONICAL_GP_FRONTIER.md): exact
  clipped-increment ratio, classical-GP refresh countermodel, compactness
  obstruction and physical transfer target.

The new capstone is `AttackOnYM.NSE_YM_COFINAL_GP_GAP_COLLAPSE`.
The actual YM realization, GP identification and cofinal dynamical
estimate are still open. No new custom research axiom was introduced.

## Physical ground-state capacity frontier (B-Tier)

[GROUNDSTATE_CAPACITY_TRANSFER.md](B-Tier/GROUNDSTATE_CAPACITY_TRANSFER.md)
derives the finite-lattice Kogut–Susskind ground-state form identity,
an optimized one-coordinate shell capacity, joint NSE curvature-energy
and GP concentration, and the explicit electric-gradient estimate.
The new open target is `NSE_YM_GROUNDSTATE_CAPACITY_TRANSFER`: a
vanishing normalized vacuum shell energy on a matched regulator diagonal,
with fixed-physical-time normalized witness survival.
The concrete covariant lattice regulator is a candidate, not an
established continuum curvature identification. No new Lean source,
axiom, native compilation or evidence promotion is made by this extension.

## Local electric response and color alignment (B-Tier)

[LOCAL_ELECTRIC_RESPONSE.md](B-Tier/LOCAL_ELECTRIC_RESPONSE.md)
removes volume loss in the electric derivative estimate, derives the
exact local Lie-current norm and its Abelian cancellation, retains
the GP spectral variance, and obtains a stronger classical occupation
bound. It also proves the full-resolution obstruction to naive
cutoff power counting. The remaining target is
`NSE_YM_LOCAL_COLOR_SPECTRAL_SHELL_TRANSFER`, an actual vacuum shell
estimate with normalized continuum witness survival. The alternative
scale family is B-Tier only and does not replace the canonical Lean
scale endpoint. No new custom axiom or compilation.

## Physical vacuum color localization and collective susceptibility (B-Tier)

[VACUUM_COLOR_LOCALIZATION.md](B-Tier/VACUUM_COLOR_LOCALIZATION.md)
derives a volume-independent single-link log-gradient bound for the
actual finite-lattice ground state, conditional Abelian holonomy tube
probabilities and a strict/soft electric localization penalty. Thin
tube-localized low-energy witnesses are excluded, not all GP witnesses.
The new alternative open route is
`NSE_YM_COLLECTIVE_GP_SUSCEPTIBILITY_TRANSFER`: a connected vacuum
structure factor dominating the local electric response, with
normalized continuum witness survival. No new research axiom,
Lean execution or evidence promotion.

## Positive GGH sections and the auxiliary singlet gap (B-Tier)

[GGH_FOURIERMAN_UNIFORM_SPECTRAL_GAP.md](B-Tier/GGH_FOURIERMAN_UNIFORM_SPECTRAL_GAP.md)
derives an exact critical heat graph, uniform tangent and finite-Gram
coercivity on bounded Fourierman-action sections, a section residual
exclusion estimate, and actual auxiliary Gram-gap liminf collapse
under the selected NSE obstruction. It constructs a quadratic
globally adjoint-singlet Fock quantization with exact positive gap
on each regular section. The remaining physical target is
`GGH_YM_BIDIRECTIONAL_PHYSICAL_GRAM_BRIDGE`: an actual local-gauge
physical realization and the appropriate lower/upper bounded
spectral comparisons. Global singlet quantization is not interacting
continuum Yang-Mills. The critical norm is a separate calibrated
tangent construction; the frozen GGH high-order root is unchanged.
No new custom axiom or native compilation.

## Physical local-gauge GGH packet receiver (B-Tier)

[GGH_YM_LOCAL_GAUGE_SINGLET_ADMISSION.md](B-Tier/GGH_YM_LOCAL_GAUGE_SINGLET_ADMISSION.md)
constructs actual local-gauge-invariant SU(2) Wilson-loop trial states
for finite GGH two-particle packets. Exact Haar covariance and
conditional vacuum comparison give a nondegenerate isometric
admission and a positive finite-regulator packet energy floor.
A two-Hamiltonian-moment sandwich isolates the leakage needed
to compare physical and auxiliary Ritz Cayley operators.
The open target is `GGH_YM_PHYSICAL_PACKET_MOMENT_BRIDGE`;
physical tangent-to-loop selection, uniform energy comparisons
and continuum witness survival remain unproved. No new axiom
or native compilation.

## Polynomial GGH packet coercivity and coherent fourth moment (B-Tier)

[GGH_YM_POLYNOMIAL_PACKET_COERCIVITY.md](B-Tier/GGH_YM_POLYNOMIAL_PACKET_COERCIVITY.md)
uses single-link vacuum log-Lipschitz control and finite-degree SU(2)
quadratic jets to replace exponential packet covariance and energy
estimates by polynomial bounds. Under a conditional logarithmic
weak-coupling scaling, fixed-dimensional bare packets have diverging
physical form energy; this restricts the previous first-moment route
rather than the full physical spectral gap. The coherent rank-one
packet energy is bounded in terms of a connected fourth-to-second
vacuum moment and Wilson-loop dressing overlap. The new open target is
`GGH_YM_COHERENT_QUARTIC_SUSCEPTIBILITY_TRANSFER`, with actual physical
selection and normalized continuum matching. No new custom axiom or
native compilation.
