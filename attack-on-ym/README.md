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
No Lean package, worker assignment, CI request, compilation, or kernel audit
has been created. The scalar implication is a formalization candidate only.
Do not promote this conditional skeleton to an unconditional counterexample.
