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