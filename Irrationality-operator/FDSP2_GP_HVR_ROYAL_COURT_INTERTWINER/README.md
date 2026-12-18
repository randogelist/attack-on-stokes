# FDSP2_GP_HVR_ROYAL_COURT_INTERTWINER

**Package status:** FROZEN — architecture and endpoint names S01–S08.
**Classification:** A-Tierable-potential.
**Branch:** main
**Research baseline observed before freeze:** e96f4e81be297f1c3b6c2b84358a5cb41145d2c1
**Workflow authority observation:** workflows-paradise@286f544daf68c3dbb0aba5f3493f105d92157d78 (not a new provider-pin adoption).

This package connects the FDSP₂ mixed-jet specialization, the code-dependent positive GP measures, their matrix-valued HVR resolvents, the auxiliary coefficient-generating resolvent and its pole filtration, and the Royal Court perfect-set independence mechanism.

The freeze fixes the S01–S08 names, scopes, interfaces, dependency order and evidence boundaries. It does **not** claim that the Lean modules exist, compile, or have been worker-verified. No Lake registration or default-target change is made by this documentation freeze.

## Frozen spine

| Stage | Frozen package | Public endpoint |
|---|---|---|
| S01 | S01_FDSP2_Arithmetic | FDSP2_MIXED_JET_COORDINATE |
| S02 | S02_GP_Measure | FDSP2_GP_DERIVED_MEASURE_MOMENTS |
| S03 | S03_HVR_Resolvent | FDSP2_GP_MATRIX_HVR_RESOLVENT |
| S04 | S04_Common_Intertwiner | FDSP2_GP_HVR_MOMENT_INTERTWINER |
| S05 | S05_Pole_Filtration | FDSP2_COEFFICIENT_RESOLVENT_POLE_FILTRATION |
| S06 | S06_Tail_Rank | CS08_TAIL_RANK |
| S07 | S07_Royal_Court | ROYAL_COURT_ENHANCED_INDEPENDENCE |
| S08 | S08_Conditional_Closure | FDSP2_GP_HVR_ROYAL_COURT_INTERTWINER |

The common foundation S00 is shared infrastructure and is deliberately outside this S01–S08 freeze. The differential-field transfer is a separate extension and is not part of S08.

## Strategic anchor: P_ADMISSION

[P_ADMISSION_STRATEGIC_ANCHOR.md](P_ADMISSION_STRATEGIC_ANCHOR.md) freezes P_ADMISSION as an external strategic identity attached primarily at the S02–S04 GP/HVR interface. It connects the canonical arithmetic relation, differential P-functional, admissible tangent, GP Gram/Riesz representation and HVR response. It is not a theorem and is not required by S08. The canonical undeformed GP measure is not identified with a code-dependent S02 measure without a separate proved map; likewise the fixed P-coordinate vector is not identified with all S08 code-dependent mixed-jet values. The separate bridge endpoint is P_ADMISSION_GP_HVR_COMPATIBILITY.

## Navigation

- PACKAGE_FREEZE.md — normative frozen scope and endpoint contracts.
- DEPENDENCY_GRAPH.md — exact dependency DAG and bridge boundaries.
- EVIDENCE_REGISTER.md — current derivation and verification status.
- Spine/ — reserved location for future native source modules; no source modules are asserted present by this freeze.

## External strategic anchor: P_ADMISSION

P_ADMISSION is frozen as a strategic identity outside S01–S08. Its compatibility bridge to this package is [P_ADMISSION_GP_HVR_COMPATIBILITY.md](P_ADMISSION_GP_HVR_COMPATIBILITY.md). The bridge identifies the secondgen P-admission Gram as a finite block-Hankel lift of the q=0 S03 HVR moment matrices. The code-weighted Gram dominates the canonical GP Gram because A_c(t)≥1, so the existing finite strict-Gram cutoff is inherited. The same P-functional therefore has two finite Riesz representatives, related by an explicit Gram transport map.

This is an external attachment only: no S01–S08 endpoint, module interface, or dependency order is changed. The bridge does not prove relation persistence, global P-closure, or OZDI.

## External PNT-DAI attachment

The P_ADMISSION anchor also attaches to the relation-sensitive PNT-DAI receiver through [DAI/PNT_DAI_P_ADMISSION_GP_HVR_MERGED_SPINE.md](../../../DAI/PNT_DAI_P_ADMISSION_GP_HVR_MERGED_SPINE.md). The exact common object is the evaluated gradient g_(k,m) of P at Z_(k,m)=ζ^(m)(2k+3): PNT-DAI's moment combination is the P-functional evaluated on the Mangoldt moment tangent h_s(k,m)=(-1)^m D.moment(m,s+2k+3). The corresponding arithmetic measure μ_Λ=ΣΛ(n)n^(-3)δ_(n^(-2),log n) is distinct from both the canonical GP measure and S02's code-dependent measures. Its Mellin/HVR response and the DAI PFA square-pole resolvent use the same coefficient sequence b_P. This is an external bridge; it does not change S01–S08 or make S08 a prerequisite for the conditional OZDI receiver.

## Mathematical conventions

Let c be an admissible FRONTDOOR code and
\[
A_c(z)=1+\sum_{j\geq0}a_jz^{j+1},
\qquad
a_j=\frac{c(j)}{\operatorname{denom}(b,j+1)}.
\]
For a primitive character χ, k≥1, and m,q≥0, define the concrete specialization
\[
V_{\chi,k,m,q}(c)=
\left.\partial_s^m\partial_t^q
\sum_{n\geq1}\chi(n)A_c(t/n^2)n^{-(s+2k+1)}
\right|_{s=0,t=1}.
\]
Each character coordinate uses its own characterTwist χ in the FDSP₂ source interface.

Define the q-derived positive measure
\[
\mu_{c,q}=\sum_{n\geq1}
A_c^{(q)}(n^{-2})n^{-(2q+3)}\delta_{n^{-2}}.
\]
Then
\[
V_{\chi,k,m,q}(c)
=\int \chi(n)(-\log n)^m t^{k-1}\,d\mu_{c,q}(t),
\]
where the integrand is interpreted on the discrete support t=n^{-2}.

For a finite set of channels Λ⊂{(χ,m)}, put
\[
v_n=((\chi(n)(-\log n)^m))_{(\chi,m)\in\Lambda}
\]
and
\[
M_{c,q,\Lambda}
=\sum_{n\geq1}A_c^{(q)}(n^{-2})n^{-(2q+3)}
v_nv_n^*\delta_{n^{-2}}.
\]
This is a positive semidefinite matrix-valued measure. Including the base channel (1,0), its principal-column moments recover Vχ,k,m,q(c).

There are **two distinct resolvents** in the frozen architecture:
1. the code-dependent GP/HVR resolvent of μc,q or Mc,q,Λ, supported in [0,1];
2. the auxiliary coefficient-generating resolvent Hχ,k,m(z), with poles at z=n², used in S05 to separate the digit-coefficient rows.

They are related through the common FDSP₂ coefficient/moment identities, but they are not identified as the same measure or the same resolvent.