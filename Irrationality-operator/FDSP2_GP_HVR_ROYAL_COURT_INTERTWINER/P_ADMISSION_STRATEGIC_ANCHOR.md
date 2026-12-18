# P_ADMISSION_STRATEGIC_ANCHOR

**Identity:** P_ADMISSION
**Status:** FROZEN AS A STRATEGIC IDENTITY / EXTERNAL ANCHOR.
**Classification:** conjectural/proof-obligation-bearing convergence node; not an established theorem.
**Relation to S01–S08:** cross-cutting external anchor. It is not a prerequisite for the frozen S08 theorem and does not alter any S01–S08 endpoint.
**Implementation bridge:** [P_ADMISSION_GP_HVR_COMPATIBILITY.md](P_ADMISSION_GP_HVR_COMPATIBILITY.md) — finite-dimensional on-paper bridge, Lean formalization pending.

## 1. Frozen identity

P_ADMISSION is the common finite-relation admission interface joining:

1. an arithmetic polynomial relation P(Z)=0 on the canonical GP moment coordinates;
2. its finite-support evaluated gradient;
3. the differential P-functional along an explicitly admissible tangent;
4. the finite GP Gram quadratic form and its Riesz representation;
5. the HVR/resolvent realization of the same finite Gram response.

For finite I⊂ℕ×ℕ, use
\[
Z_{k,m}=\zeta^{(m)}(2k+3),\qquad (k,m)\in I,
\]
and
\[
\mathfrak P_P(h)
=\sum_{i\in I}(\partial_iP)(Z)\,h_i.
\]
The exact directional-derivative identity is
\[
\mathfrak P_P(h)
=\left.\frac{d}{d\varepsilon}
P(Z+\varepsilon h)\right|_{\varepsilon=0}.
\]

The canonical GP measure is
\[
\mu_{\rm GP}
=\sum_{n\geq1}n^{-3}\delta_{(n^{-2},\log n)},
\]
with mixed moments
\[
\int t^k(-x)^m\,d\mu_{\rm GP}(t,x)
=\zeta^{(m)}(2k+3).
\]
Its finite feature Gram is
\[
K^{(M)}_{ij}
=\sum_{n\leq M}n^{-3}\phi_i(n)\phi_j(n),
\qquad
\phi_{(k,m)}(n)=n^{-2k}(-\log n)^m.
\]

The strategic admission identity is the finite-dimensional compatibility
\[
\boxed{
\mathfrak P_P(h)
=
\langle r_P,h\rangle_{K^{(M)}}
}
\]
for a Riesz coefficient vector r_P, on the declared finite coordinate set and with the exact real/complex pairing conventions fixed by the implementation. The vector r_P must be constructed from the finite Gram system; it must not be inserted as an unexplained witness.

The HVR representation is the corresponding resolvent pairing for this same finite Gram operator. It must preserve the two-vector/cross-resolvent form when coefficients are complex; positivity of a diagonal quadratic form alone does not establish the required complex linear functional identity.

## 2. What is frozen strategically

P_ADMISSION is the project convergence node at which the following structures are intended to meet:

- arithmetic relation ideal and exact evaluation kernel;
- evaluated polynomial gradient and directional P-functional;
- admissible FDSP tangent and its support;
- GP moment Gram and strict finite Gram cutoff;
- constructive inverse-Gram/Riesz representation;
- HVR resolvent representation of the finite Gram response.

The identity is strategic because it provides a common admission interface for later arithmetic/spectral receiving branches. It does not itself prove faithfulness, relation elimination, global coverage, or any downstream independence theorem.

## 3. Existing source and exact limitation

Existing source:
- secondgen/PreLean/Spine/Admission/PAdmissionNode.lean
- secondgen/PreLean/Spine/Admission/PFunctional.lean
- secondgen/PreLean/Spine/Arithmetic/GPFiniteGram.lean

Existing paper records:
- secondgen/PreLean/P_ADMISSION_DIRECTIONAL_DERIVATIVE.md
- secondgen/PreLean/P_ADMISSION_GP_RIESZ_REPRESENTATION.md
- secondgen/PreLean/P_ADMISSION_FINITE_GRAM_CONSTRUCTOR.md
- secondgen/PreLean/P_ADMISSION_NODE_CONSTRUCTION.md

The current PAdmissionNode is witness-carrying: strict Gram positivity, Riesz coefficients and the Gram-representation equality occur as fields. Its accessors return those fields. This is not yet a constructor theorem proving that every eligible arithmetic relation yields such a node.

The finite Gram constructor dossier gives a constructive route conditional on a strict-Gram cutoff, but the constructor is not implemented/verified here. The boundary relation-persistence obstruction remains distinct: function-germ independence or full-rank tangent data alone do not eliminate numerical boundary relations.

## 4. Attachment to frozen S01–S08

P_ADMISSION is attached as an external strategic anchor, with its primary contact at S02–S04:

- S02 provides the code-dependent GP-derived measures and their moment identities.
- P_ADMISSION uses the canonical undeformed GP measure μ_GP and its finite Gram blocks.
- S03 provides matrix-valued HVR resolvents for finite-channel measures.
- S04 is the natural compatibility boundary for expressing the P-functional's GP Gram/Riesz response in HVR resolvent language.

S01 supplies the FDSP₂ differential/tangent vocabulary. S05–S06 provide an independent auxiliary coefficient-resolvent pole filtration and tail-rank route. S07–S08 provide numerical mixed-jet independence on a perfect family.

**Required interface gap — refined:** the canonical undeformed μ_GP is still not identified with a code-dependent S02 measure μ_(c,q), and no admissible code with A_c≡1 is assumed. The new compatibility bridge instead constructs the q=0 code-weighted HVR block-Hankel Gram Kᶜ, proves Kᶜ⪰K⁰ from A_c≥1, and transports the same finite P-functional between their two Riesz representatives. This is an explicit finite Gram compatibility map, not equality of the two measures or their resolvents.

Likewise, P_ADMISSION's canonical coordinates Z_(k,m) are not silently identified with all S08 code-dependent values V_(χ,k,m,q)(c). The coordinate/shift map and its evaluation domain must be stated and proved.

The proposed bridge is:
P_ADMISSION_GP_HVR_COMPATIBILITY.
It is a separate conditional bridge. Until proved, P_ADMISSION is an anchor beside the S01–S08 spine, not an extra arrow required by S08.

## 5. Frozen architecture

S01 → S02 → S03 → S04
S01 → S05 → S06
P_ADMISSION --(proposed compatibility)--> S02/S03/S04
S01 + S04 + S06 → S07 → S08

The P_ADMISSION edge is proposed, not an established implication. Removing or failing this bridge does not invalidate the independent S01–S08 route.

## 6. Open obligations retained

- Construct the Riesz vector from the actual finite Gram matrix.
- Prove strict positivity/invertibility at a concrete cutoff with exact hypotheses.
- Reconcile real Gram geometry with the complex-linear P-functional.
- Prove the admissible tangent is the one induced by the intended FDSP deformation.
- Establish the common GP/HVR resolvent identity for the same finite operator.
- Reconcile canonical μ_GP with the S02 q-derived code measures without assuming a nonexistent constant admissible code.
- Prove any P-relation persistence/annihilation or relation-elimination theorem separately.
- Prove any transfer from P_ADMISSION to S08 enhanced coordinates separately.

No RH, QQRH, PNT, P-admission truth, OZDI, or differential-algebraic independence is inferred by this strategic freeze.

## 7. Freeze rule

The name P_ADMISSION, its role as strategic convergence identity, the finite relation/P-functional/GP Gram/HVR interface, and the separation between anchor and S01–S08 root are frozen.

Proof improvements may be made under the frozen interface. Any change to the identity, coordinate domain, Gram pairing, or dependency edge requires an explicit revision note. No AX/BX promotion, native verification, or global closure is implied by this freeze.


## Attachment to CX_PNT_DAI

The P_ADMISSION anchor has a second, relation-sensitive receiver: [DAI/PNT_DAI_P_ADMISSION_GP_HVR_MERGED_SPINE.md](../../DAI/PNT_DAI_P_ADMISSION_GP_HVR_MERGED_SPINE.md). Both use the same canonical coordinate family Z_(k,m)=ζ^(m)(2k+3) and the same evaluated gradient g_(k,m)=(∂_(k,m)P)(Z). The PNT-DAI moment combination is exactly the P-functional evaluated on h_s(k,m)=(-1)^m D.moment(m,s+2k+3). For canonical von-Mangoldt moment data this is a Mellin transform against μ_Λ=ΣΛ(n)n^(-3)δ_(n^(-2),log n). This Mangoldt measure is distinct from μ_GP and from S02's code-dependent μ_(c,q).

The DAI coefficient sequence b_P(n-1) is also the coefficient sequence of the auxiliary PFA square-pole resolvent H_P(z), while PNT-DAI uses Λ(n)b_P(n-1) as its Dirichlet coefficient. Thus the conditional moment-annihilation input, coefficient recovery and prime-pole elimination connect P_ADMISSION to the S05/S06 prime-residue mechanism. The direct Joint* source route is present but has not been included in the historical prefix worker pass. The PNT-DAI analytical admission remains open and is source-claimed equivalent to OZDI for the canonical moment instance; it is not inferred from RH by the receiver.


## Completed-zeta / AHVR logarithmic response attachment

The PNT-DAI Mangoldt moment-test vector has the exact identity v_s^D(k,m)=(-1)^mD.moment(m,s+2k+3)=L^(m)(s+2k+3), where L=-ζ'/ζ on Re(s)>1. The completed-zeta factorization expresses each L^(m) as a derivative of -ξ'/ξ plus explicit gamma, pole and normalization corrections. The principal AHVR CharacterWitness supplies the zero-resolvent representation of ξ'/ξ on its initial domain. The PNT-DAI transform is therefore a finite P-dependent shifted derivative combination of the principal AHVR response. The missing step is a P-dependent moving-resolvent test transfer with uniform shift and zero-tail control; fixed compact-test weak convergence does not supply it. See [DAI/PNT_DAI_COMPLETED_ZETA_LOGDERIVATIVE_AHVR_BRIDGE.md](../../DAI/PNT_DAI_COMPLETED_ZETA_LOGDERIVATIVE_AHVR_BRIDGE.md). This is a proposed analytical provider, not a proof of relation-sensitive annihilation.


## Arithmetic Zariski-tangent layer

The PNT-DAI branch gives P_ADMISSION a precise algebraic tangent interpretation. For the relation ideal I_Z=ker(ev_Z), define T_Z(I_Z) as the directions v satisfying ∇P(Z)·v=0 for every P∈I_Z. The positive arithmetic shift vectors v_a(k,m)=ζ^(m)(2k+2a+3) are the proposed tangent directions. Their finite-support tails span every coordinate block, so if all v_a belong to T_Z(I_Z), the tangent space is full and the relation ideal is zero (OZDI). See [P_ADMISSION_ZARISKI_TANGENT_SHIFT_CRITERION.md](../../DAI/P_ADMISSION_ZARISKI_TANGENT_SHIFT_CRITERION.md).

The existing PAdmissionNode's arbitrary tangent witness is not enough: it must be connected to these arithmetic shift directions, or an independent AHVR theorem must prove their annihilation. This is the exact relation-sensitive gap. The finite AHVR entry detector is documented in [PNT_DAI_AHVR_FINITE_SHIFT_DETECTOR.md](../../DAI/PNT_DAI_AHVR_FINITE_SHIFT_DETECTOR.md).


## RR-Herglotz spectral realization candidate

The PNT-DAI branch now records a proposed dual transport from the AHVRPNT germ coefficients to the normalized RR coefficient sequence and its unit-circle Herglotz measure. For a finite P-gradient readout c+λ·a, a genuinely invertible lower-triangular AHVRPNT-to-RR map T would give c+(T_N^{-T}λ)·r at finite truncation. The RR Herglotz measure then realizes the finite RR pairing as a circle integral. This could provide the spectral representation of the P-functional that the current finite GP Riesz witness lacks.

This remains a separate candidate bridge. The existing RR source has not yet supplied diagonal nonvanishing/inverse bounds, and its KGRH parameter L≥2 does not directly cover the principal modulus-one PNT-DAI slice. Positivity supplies norm bounds, not relation annihilation. See [P_ADMISSION_AHVRPNT_RR_HERGLOTZ_INTERTWINER.md](../../DAI/P_ADMISSION_AHVRPNT_RR_HERGLOTZ_INTERTWINER.md).
