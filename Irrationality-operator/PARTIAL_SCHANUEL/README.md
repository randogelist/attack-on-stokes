# PARTIAL_SCHANUEL — restricted FDSP₂ supporting endpoint

Status: A-Tierable-potential; conditional source assembly has historical native work-pass evidence, but provider assumptions remain open.  
Role: optional stronger result supporting the classical SCHANUEL research program.  
Canonical universal target: [../SCHANUEL/README.md](../SCHANUEL/README.md).

## Exact restricted endpoint

For fixed admissible FDSP₂ data, branch parameter rho>0 and dilation lambda>0, define

  h_k = rho(log rho + 2 pi i k),
  f_k(s) = F_{A_c}(s+h_k,lambda),
  D_rho = {s : 1 < Re(s)+rho log rho},
  z_k = f_k(s₀).

The frozen conditional endpoint asks for one countable E⊂D_rho such that, for every s₀∈D_rho\E:

1. every finite branch-value family (z_k) is Q-linearly independent;
2. for every nonempty finite I⊂N,
   trdeg_Q Q(z_k, exp(z_k) : k∈I) ≥ |I|+1.

It also records the countable-family transcendence-degree capstone. The finite +1 conclusion is stronger than the classical Schanuel lower bound on this designated family, but is not universal.

## Correct role toward classical SCHANUEL

This endpoint may provide a strong test case and reusable lemmas. It is not a prerequisite for the universal conjecture, and its +1 clause is not required by the classical target.

The universal target is for arbitrary finite Q-linearly independent complex tuples. This package only treats the designated FDSP₂ branch family. No arbitrary-tuple realization or universal adapter is currently established.

## Existing source and evidence

The opt-in Lake library PartialSchanuel contains:
- Core_uncompiled.lean — branch shifts and extraction of the FDSP₂ value-germ subfamily;
- AxBridge_uncompiled.lean — explicit finite Ax provider interface;
- Specialization_uncompiled.lean — explicit common exceptional-set provider interface;
- Main_uncompiled.lean — conditional assembly.

The historical run #1657, request partial-schanuel-ax01-ba8caec-e01-r6, worker leaner-e-01, exit code 0, compiled the conditional interface assembly. It did not discharge AxFiniteObservationProvider or NumericalSpecializationProvider and did not verify the universal SCHANUEL conjecture.

## Supporting lanes

- Value-only specialization: potentially proves algebraic independence of the numerical value sequence for generic points of this FDSP₂ family; it does not prove arbitrary-tuple coverage.
- Differential Ax lane: targets the restricted finite +1 bound; its exact published theorem application and actual field hypotheses remain open.
- Countable capstone: exact aleph-zero transcendence degree for the generated countable observation field; optional for classical finite SCHANUEL.

## Historical documents

The existing BASE_IDENTITIES.md, DEPENDENCY_CHAIN.md, PROOF_SPINE.md,
FORMALIZATION_PLAN.md, PRELEAN_AUDIT.md and BRIDGE_REGISTER.md retain the
detailed restricted derivations, source mapping and immutable evidence history.
They are not the canonical proof spine for universal SCHANUEL.

The current restricted dependency layout is [SPINE_LAYOUT.md](SPINE_LAYOUT.md).
