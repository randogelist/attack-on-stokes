# P-Admission_OZI_specialisation

Branch: `main`  
Parent project: `Irrationality-operator` (transcendence research)  
Target: algebraic independence of the odd zeta values  
Status: B-Tier research package; conditional receiver derived on paper; principal analytic-arithmetic frontier open.

## Objective

Organize a value-only specialization of the P-admission programme around

[
Z_k:=\zeta(2k+3),\qquad k\geq0,
]

with terminal target

[
\operatorname{AlgInd}_{\mathbb Q}\{Z_k:k\geq0\}.
]

The package uses the Apéry spectral representation, the SOLOBOLO positive moment geometry, and a polynomially twisted KINGS prime product. The intended conjectural input is Stage C: cofinal zero-free continuation for every finite polynomial observable. The downstream receiver is organized as C → B → A → OZI.

## Scope boundary

This package concerns the **values**
`ζ(3), ζ(5), ζ(7), …`, not the larger derivative family
`ζ^(m)(2k+3)` called OZDI in the existing source package.

It is a specialization under `Irrationality-operator/`; it does not replace or rewrite:

- [FDSN_OZDI_TRANSFER](../FDSN_OZDI_TRANSFER/README.md), which targets the derivative-family OZDI statement;
- [FDSP2_HYPERTRANSCENDENCE](../FDSP2_HYPERTRANSCENDENCE/README.md);
- [FDSN_ARITHMETICS](../FDSN_ARITHMETICS/README.md);
- [BKQRH_OZI/CX_01_OZDI](../../BKQRH_OZI/CX_01_OZDI/CX_01_OZDI_B-TIER.txt), which owns the canonical derivative-index P-functional.

### Two notions of admission must not be conflated

1. **Canonical derivative P-functional admission** is the existing relation-sensitive annihilation statement for the coefficient sequence built from the evaluated derivatives (\zeta^{(m)}(2k+3)).
2. **This folder's OZI-value specialization** defines a polynomial KINGS weak-cofinal admission condition for (F(Z_0,\ldots,Z_r)).

The second is the admission criterion used by the new conditional receiver. An exact identity transporting the existing derivative-index P-functional into this polynomial phase admission has not been proved and is not assumed. See [SPINE.md](SPINE.md).

## Reduced downstream chain

The letter labels are **representational stage markers**, not a requirement that the proof contain exactly three intermediate stages. Split, merge, or insert stages whenever the mathematics benefits from a more precise dependency boundary. The current coarse outline is

\[
\boxed{\mathbf C\to\mathbf B\to\mathbf A\to\mathrm{OZI}},
\]

but the maintained spine should use as many named stages as the actual derivation requires.

- **C (current outer input):** polynomial KGRH strong cofinality.
- **B (current analytic receiver):** polynomial KINGS weak cofinality / vanishing normalized Abelian residue. This may be split into continuation, logarithmic-derivative regularity, and Abelian-limit stages.
- **A (current arithmetic-algebraic receiver):** transcendence of every nonconstant rational polynomial observable of the odd-zeta tuple. This may be split into rational-phase exclusion, algebraic-value exclusion by minimal-polynomial composition, and universal transcendence.
- **OZI:** algebraic independence of `ζ(3), ζ(5), …`.

Stage A is equivalent to OZI. The proof from weak cofinal admission to A uses polynomial composition with a minimal polynomial; it is not merely an individual irrationality argument.

## New intermediate construction

[TENSOR_PHASE_LIFT.md](TENSOR_PHASE_LIFT.md) constructs a finite tensor representation of each polynomial observable and an exact tensor-exponential series for the KINGS phase. It corrects the invalid general identification between the exponential of an expectation and the expectation of an exponential. The prime zero-free continuation remains open.

## Navigation

- [SPINE.md](SPINE.md): exact mathematical chain and proof dependencies.
- [CX_POLYNOMIAL_KGRH.md](CX_POLYNOMIAL_KGRH.md): the explicit strong cofinal CX and its weak consequence.
- [P_ADMISSION_SPECIALISATION.md](P_ADMISSION_SPECIALISATION.md): definition of the value-only admission condition and its relation to the canonical P-functional.
- [PRELEAN_PLAN.md](PRELEAN_PLAN.md): proposed Lean module layout and exact formal obligations.
- [P-Admission_OZI_specialisation_B-TIER.txt](P-Admission_OZI_specialisation_B-TIER.txt): endpoint register, derivations, gaps and evidence status.

## Evidence and execution

Source snapshot inspected: `randogelist/attack-on-stokes@2cc9e1c6b80ca5970bada13f871bda29104604cb`.

The consumer CI contract reports provider observation
`randogelist/workflows-paradise@286f544daf68c3dbb0aba5f3493f105d92157d78`.
That is an observation, not a provider-pin adoption. The current provider main was separately observed at
`d6e45427d42404ef1dc0b6e3962c917522965e30`; no adoption is made here.

This publication creates research documentation only. No Lean/Lake execution, worker assignment, CI dispatch, kernel audit, source compilation, evidence promotion, project-goal change, or provider-pin change is performed or implied.
