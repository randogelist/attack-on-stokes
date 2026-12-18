# S01–S08 evidence register

**Freeze:** S01–S08 architecture frozen.
**Overall classification:** A-Tierable-potential.
**Overall proof status:** not Lean-verified; no native CS08 worker result is claimed.

| Stage | Paper/source state | Lean state | Native evidence |
|---|---|---|---|
| S01 FDSP₂ arithmetic | Exact mixed-jet coefficient identity derived from existing FDSP₂ source | Existing parent source; CS08 adapter prepared | Exact parent receipt/source closure not reconciled for this integration |
| S02 GP measure | q-derived positive measure and character/log moment identity derived | No frozen S02 source module | None claimed |
| S03 HVR | Positive finite-channel matrix measure and Herglotz moment expansion specified | No frozen S03 source module | None claimed |
| S04 Intertwiner | Exact coordinate/moment/Taylor-coefficient identity derived on paper | No frozen S04 source module | None claimed |
| S05 Pole filtration | Auxiliary coefficient resolvent and local principal-part identity derived | No Lean formalization claimed | None claimed |
| S06 Tail rank | Pole-order descent plus ordinary prime-row donor derived conditionally | Source donor candidate exists; proof uncompiled | Parent receipt/source closure reconciliation pending |
| S07 Royal Court | Binary unisolvence and full-carrier fusion route derived | Existing CS08 adapter source is prepared but not compiled; provider not implemented in Lean | None claimed |
| S08 Closure | Exact public theorem statement and assembly graph frozen | Not compiled | None claimed |

## P_ADMISSION strategic anchor

P_ADMISSION is frozen as an external strategic identity, not as a proved theorem or S08 prerequisite. Existing source includes PAdmissionNode, PFunctional and GPFiniteGram. The current PAdmissionNode is witness-carrying: strict Gram positivity, Riesz coefficients and the Gram representation are supplied as fields; a general constructor from relation data is not established. The finite Gram constructor remains conditional on a strict-Gram cutoff, and relation persistence is a separate obstruction. The new compatibility endpoint P_ADMISSION_GP_HVR_COMPATIBILITY is not yet proved. In particular, canonical undeformed μ_GP and code-dependent S02 μ_(c,q) are not identified without a separate common-moment map.

## Parent evidence references

- FDSP₂ source donor: FDSP2_HYPERTRANSCENDENCE/Spine/Family.lean, historical source ref c82cc4f4.
- Existing CS08 source candidates: ROYAL_COURT_IDENTITIES/CS08_ORDINARY_ROW_DONOR.lean and CS08_FULL_CARRIER_PERFECT_INDEPENDENCE.lean.
- Existing Royal Court/KINGS donor evidence is scoped to its exact historical source and does not verify CS08.
- The FDSP₂ R4 pass is reported in later documentation, but its request-bound receipt and exact transitive source closure have not been reconciled here. Parent native evidence for this integration remains UNKNOWN.

## External P_ADMISSION bridge

[P_ADMISSION_GP_HVR_COMPATIBILITY.md](P_ADMISSION_GP_HVR_COMPATIBILITY.md) derives a finite-dimensional attachment: the q=0 S03 HVR moment sequence yields a block-Hankel Gram Kᶜ on the secondgen P coordinates; A_c(t)≥1 gives Kᶜ⪰K⁰, so the existing canonical GP strict-Gram cutoff implies strict positivity of Kᶜ. The same P-functional has canonical and HVR-weighted Riesz representatives related by an explicit Gram transport. This remains an on-paper bridge; it does not prove that the P-functional is an FDSP deformation derivative, that relations persist, or that the relation ideal is zero. No source module or native verification is claimed.

## Non-promotions

This freeze does not:
- promote any endpoint to AX or BX;
- make the package A-Tierability-ready;
- establish a Lean work pass, final certification, database admission, or publication;
- alter the frozen KINGS cardinal-spectrum theorem;
- prove differential-algebraic independence;
- prove P-admission or OZDI;
- adopt a new workflow-provider pin;
- authorize compilation or worker submission.

## Workflow observation

The consumer repository records provider observation
randogelist/workflows-paradise@286f544daf68c3dbb0aba5f3493f105d92157d78 in CI_WORKFLOW.md and ci/workflow.json. The provider NOTE-0051 makes native E-backed WSL-Leaner the sole new-work route and retires Netcup. The provider pin remains an observation, not an adoption. Its production runtime is specified but unimplemented/unverified. This documentation freeze makes no execution request.

## External PNT-DAI / P_ADMISSION integration audit

The exact P-functional/moment-tangent identity is derived by unfolding the source definitions: pGradientMomentCombination(D,P,s)=PFunctional(P,h_s^D), with h_s^D(k,m)=(-1)^m D.moment(m,s+2k+3). For canonical von-Mangoldt moment data this is the Mellin transform of the P-gradient symbol against μ_Λ=ΣΛ(n)n^(-3)δ_(n^(-2),log n). The same b_P(n−1) coefficients occur in the DAI PFA square-pole resolvent H_P(z), while the PNT-DAI Dirichlet series weights them by Λ(n). This gives an exact proposed bridge from relation-sensitive moment annihilation to vanishing of prime-square residues.

Source facts:
- PNTDAIConditionalClosure.lean defines PNT_DAI as RelationImpliesMomentAnnihilation.
- JointClosure.lean defines CX_PNT_DAI := PNT_DAI canonicalPrincipalMomentData.
- JointMomentBackend.lean derives canonical reconstruction and coefficient summability from the exact von-Mangoldt Dirichlet-series law.
- JointPrimeDetector.lean supplies direct prime detection.
- JointConsequences.lean states CX_PNT_DAI_iff_OZDI.

Evidence boundary: the historical PNTDAIPrefixCheck native pass at source commit 2561c482e61528fff3741a454b0472ad74e9b5e2 covers the generic conditional receiver and its explicit hypotheses. It does not cover the newer Joint* modules. Their current native state is UNKNOWN. The CX_PNT_DAI relation-annihilation input is not derived by these receiver modules and is source-claimed equivalent to OZDI for the canonical instance. No RH-to-CX_PNT_DAI proof or external AHVR zero-measure identification is established here.
