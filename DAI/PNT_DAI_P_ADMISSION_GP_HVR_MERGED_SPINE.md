# PNT-DAI / P-ADMISSION / GP-HVR merged spine

**Purpose:** attach the existing CX_PNT_DAI conditional OZDI receiver to the frozen P_ADMISSION strategic identity and the frozen FDSP2_GP_HVR_ROYAL_COURT_INTERTWINER S01–S08 package.
**Status:** source-inspected integration architecture; exact finite identities derived on paper; no new native verification.
**Classification:** A-Tierable-potential integration. The relation-sensitive CX_PNT_DAI input remains conjectural and is not proved by this document.

[DAI overview and notation](README.md) · [Current parent obligations](PNT_DAI_OZDI_CONDITIONAL_CLOSURE_B-TIER.txt#L365-L375) · [Taylor and binomial comparison](PAHVRPNT_GP_RR_TAYLOR_ORDERS_B-TIER.txt#L526)

## 1. Critical source finding: what CX_PNT_DAI actually means

In the current Lean source:

- PNT_DAI(D) := RelationImpliesMomentAnnihilation(D).
- CX_PNT_DAI := PNT_DAI canonicalPrincipalMomentData.

Here RelationImpliesMomentAnnihilation(D) means:
  for every finite polynomial P with P(Z)=0,
  for every s with Re(s)>1,
  pGradientMomentCombination(D,P,s)=0.

This is **not the definition of a conventional prime number theorem**, nor does the receiver prove that RH or ordinary PNT implies it.

The theorem CX_PNT_DAI_iff_OZDI in JointConsequences.lean claims equivalence with OZDI.Statement, using the direct joint closure and converse. Thus CX_PNT_DAI is a relation-sensitive admission principle essentially equivalent to the target, once the canonical arithmetic backend and direct prime detector are accepted. It must not be presented as an independently established consequence of RH.

The Mangoldt moments are also exactly the derivatives of -ζ'/ζ. Using the completed-zeta factorization, the PNT-DAI transform becomes a finite P-dependent combination of derivatives of ξ'/ξ plus explicit gamma/pole corrections. The principal AHVR CharacterWitness supplies the zero-resolvent representation of ξ'/ξ on its initial domain. The missing transfer is now sharply localized to a P-dependent moving-resolvent test, with uniform shift and zero-tail control; fixed compact-test weak convergence is insufficient.

The intended upstream research obligation remains:
  CX_PNT (selected explicit RH/PNT/spectral hypotheses)
    -> RelationImpliesMomentAnnihilation(canonicalPrincipalMomentData).

That is the genuine analytical frontier.

## 2. Exact P-ADMISSION identification

Both secondgen/PreLean/Spine/Admission/PFunctional.lean and the PNT-DAI receiver use:
  Index = ℕ×ℕ,
  Z_(k,m)=ζ^(m)(2k+3),
  g_(k,m)=(∂_(k,m)P)(Z).

The P-functional is:
  𝔓_P(h)=Σ_(k,m) g_(k,m) h_(k,m).

For principal moment data D define the moment tangent:
  h_s^D(k,m)=(-1)^m D.moment(m,s+2k+3).

Then, by unfolding the two existing definitions:
  pGradientMomentCombination(D,P,s)
    = 𝔓_P(h_s^D).

Therefore:
  PNT_DAI(D)
    iff for every numerical relation P(Z)=0,
       𝔓_P(h_s^D)=0 for every Re(s)>1.

This is the exact algebraic attachment of PNT-DAI to the frozen P_ADMISSION identity. It uses the same evaluated gradient; no new gradient definition or coordinate renaming is needed. Geometrically, CX_PNT_DAI says that the P-functional annihilates the entire Mangoldt moment-test family s↦v_s^D. The receiver proves that this family is separating on every finite coordinate support: a nonzero gradient would produce a nonzero prime predecessor coefficient after Dirichlet uniqueness. Thus the only covector annihilating the full family is zero. This is a finite-dimensional totality/separation statement, not an assertion that the family is dense in an infinite-dimensional Hilbert completion. Crucially, v_s^D is not yet an admissible deformation tangent; the chain rule does not turn a relation at one point into its annihilation.

**Detailed derivations:** [P_ADMISSION_MANGOLDT_MOMENT_HVR_DERIVATION.md](P_ADMISSION_MANGOLDT_MOMENT_HVR_DERIVATION.md) and [PNT_DAI_COMPLETED_ZETA_LOGDERIVATIVE_AHVR_BRIDGE.md](PNT_DAI_COMPLETED_ZETA_LOGDERIVATIVE_AHVR_BRIDGE.md). The moment family h_s^D is a test vector, not an actual admissible FDSP tangent until a separate realization theorem is proved.

## 3. The Mangoldt-weighted GP measure

The canonical GP measure used by P_ADMISSION is:
  μ_GP = Σ_(n≥1) n^(-3) δ_(n^(-2), log n).

PNT-DAI's canonical moment data is built from von-Mangoldt Dirichlet coefficients. Its corresponding arithmetic measure is:
  μ_Λ = Σ_(n≥1) Λ(n)n^(-3) δ_(n^(-2), log n).

These are distinct measures. μ_Λ is positive because Λ(n)≥0, but it is not equal to μ_GP and does not dominate μ_GP pointwise: Λ(1)=0 and Λ(n)=0 away from prime powers.

For Re(s)>1:
  (-1)^m D.moment(m,s+2k+3)
    = ∫ t^(k+s/2)(-x)^m dμ_Λ(t,x).

Define the finite gradient symbol:
  G_P(t,x)=Σ_(k,m in supp(P)) g_(k,m)t^k(-x)^m.

Then:
  pGradientMomentCombination(D,P,s)
    = ∫ t^(s/2) G_P(t,x) dμ_Λ(t,x).

Equivalently, it is the Mellin transform of the P-gradient symbol against the Mangoldt-weighted arithmetic measure.

This gives a natural HVR/Mellin interpretation of the PNT-DAI moment tangent. It does not identify μ_Λ with the S02 code-dependent GP measure or with the external AHVR zero-counting measure.

## 4. HVR realization of the PNT-DAI tangent

For the arithmetic measure μ_Λ, define its finite-channel moment matrices using channels x^m:
  H_r[m,j]
    = ∫ t^r x^(m+j) dμ_Λ(t,x).

Its Stieltjes/HVR transform is:
  J_Λ(w)[m,j]
    = ∫ (1-wt)^(-1) x^(m+j) dμ_Λ(t,x)
    = Σ_(r≥0) H_r[m,j]w^r,
for |w|<1, with convergence justified by the finite logarithmic moments.

The PNT-DAI moment tangent is the corresponding Mellin family:
  h_s^D(k,m)=(-1)^m ∫ t^(k+s/2)x^m dμ_Λ.

For even s=2r, this is exactly an integer-indexed HVR moment slice. Since PNT_DAI asserts vanishing for every Re(s)>1, it annihilates every such slice with r≥1.

A useful scalar P-gradient HVR is:
  R_(P,Λ)(w)
    = ∫ [t/(1-wt)] G_P(t,x) dμ_Λ(t,x)
    = Σ_(r≥1) w^(r-1) M_P(2r).

Thus PNT_DAI implies R_(P,Λ)(w)=0 for |w|<1. This is the HVR encoding of the relation-sensitive moment admission. The analytic extension to complex s is the Mellin form; the power-series resolvent is its even-integer moment restriction.

The finite P-admission GP Riesz vector can represent the same covector g in the canonical GP Gram. The Mangoldt HVR supplies the test/moment family against which that covector is evaluated. No equality of the two Gram operators is asserted.

## 5. Exact common coefficient sequence with the DAI pole resolvent

The existing DAI source defines:
  b_P(n-1)
    = Σ_(k,m in supp(P)) g_(k,m)(-log n)^m n^(-(2k+3)),

  pGradientDirichletCoeff(P,n)
    = Λ(n)b_P(n-1).

The PFA square-pole resolvent is:
  H_P(z)=Σ_(n≥1)b_P(n-1)/(1-z/n²).

At z=n² its residue is:
  Res_(z=n²) H_P(z) = -n² b_P(n-1).

The PNT-DAI transform is:
  M_P(s)=Σ_(n≥1)Λ(n)b_P(n-1)n^(-s).

So PNT-DAI and the DAI square-pole route use the same b_P sequence:
- PFA/HVR square-pole route sees b_P(n-1);
- PNT-DAI Mellin route sees Λ(n)b_P(n-1).

If M_P vanishes on Re(s)>1, exact Dirichlet-series uniqueness gives:
  Λ(n)b_P(n-1)=0 for every n≥1.

In particular, at every prime p:
  b_P(p-1)=0, since Λ(p)=log(p)≠0.

Equivalently, every prime-square pole residue of H_P vanishes:
  Res_(z=p²) H_P(z)=0.

This is the precise bridge from PNT-DAI to the prime slice of the S05 auxiliary pole filtration. PNT-DAI does not automatically eliminate residues at all composite non-prime-power squares; the prime subset is enough for the minimal-gradient receiver.

## 6. The conditional OZDI receiver: old and new source routes

### 6.1 Prefix-verified generic receiver

PNTDAIConditionalClosure.lean exposes:
  PNT_DAI(D) + PGradientMomentReconstruction(D)
  + coefficient summability + PrimeRowsIndependent
  -> OZDI.Statement.

The staged prefix build is recorded as successful at source commit:
  2561c482e61528fff3741a454b0472ad74e9b5e2
with compiler exit zero and no sorryAx in that exact audited dependency closure.

This native result verifies the generic conditional receiver under its explicit hypotheses. It does not verify the analytical PNT-DAI admission itself.

### 6.2 New direct joint receiver

The current source additionally contains:
- JointMomentBackend.lean: derives canonical moment reconstruction and coefficient summability from the exact von-Mangoldt Dirichlet-series law by finite HasSum interchange;
- JointPrimeDetector.lean: proves separation_at_prime, detecting a nonzero finite gradient directly at a prime;
- JointPrimeRows.lean: independently derives PrimeRowsIndependent by a leading-index dominance argument and cofinality of primes, without a prime-distribution estimate;
- JointClosure.lean: ozdi_of_PNT_DAI_direct, reducing the canonical closure to CX_PNT_DAI alone;
- JointConverseCore.lean: proves PNT_DAI from OZDI and moment-data invariance;
- JointConsequences.lean: states CX_PNT_DAI_iff_OZDI.

This is a source-level simplification. The current BKQRH_OZI/lakefile.toml registers opt-in libraries PNTDAIOZDIJointClosure (including JointMomentBackend, JointPrimeRows, JointPrimeDetector and JointClosure) and PNTDAIOZDIFutureEndpoints (including JointConverseCore, JointProjections and JointConsequences). The exact native targets are +PNTDAIOZDIJointClosure:leanArts and +PNTDAIOZDIFutureEndpoints:leanArts. These Joint* modules are not included in the historical five-prefix worker pass cited above. Their native compilation and axiom audit remain UNKNOWN until exact request-bound worker results are recorded.

The direct prime detector avoids making PrimeRowsIndependent a separate hypothesis in the new joint route. In addition, JointPrimeRows.lean derives the generic PrimeRowsIndependent property from a finite leading-index argument and Euclid's cofinal-prime theorem; this is a source-level alternative to treating prime-row independence as an external CX. The older generic receiver retains it as an explicit input, but it can potentially be supplied by this derived theorem after native verification.

## 7. Revised merged architecture

Keep S01–S08 frozen. Add this DAI/P-admission attachment as a separate branch:

  P_ADMISSION
    |
    +-- canonical relation P(Z)=0, gradient g, P-functional
    |
    +-- GP canonical Gram / finite Riesz representative
    |
    +-- Mangoldt moment tangent h_s^D
           |
           v
       CX_PNT_DAI: 𝔓_P(h_s^D)=0 for every relation P and Re(s)>1
           |
           +--> Mangoldt HVR/Mellin resolvent R_(P,Λ)=0
           |
           +--> Dirichlet uniqueness
                    |
                    v
              Λ(n)b_P(n-1)=0
                    |
                    v
              prime predecessor coefficients vanish
                    |
                    +--> DAI PFA prime-square residues vanish
                    |
                    +--> direct prime detector / prime-row receiver
                              |
                              v
                         minimal-gradient contradiction
                              |
                              v
                         OZDI.Statement

In parallel, retain the frozen spectral family:
  S01 FDSP₂ mixed jets
    -> S02 code-dependent GP-derived measures
    -> S03 code-dependent matrix HVR
    -> S04 common moment intertwiner
    -> S05 auxiliary coefficient pole filtration
    -> S06 tail rank
    -> S07 Royal Court
    -> S08 full-carrier numerical mixed-jet independence.

The common contact between these branches is:
1. the same canonical P-gradient coefficients g_(k,m);
2. the same ordinary logarithmic Dirichlet rows;
3. the same prime predecessor coefficient b_P(p-1);
4. the same square-pole coefficient at z=p².

S08 does not by itself imply OZDI. The S01–S08 carrier uses admissible code-dependent points, while the PNT-DAI relation is evaluated at the canonical undeformed zeta-jet vector. The all-zero code A_c≡1 is not assumed to be an admissible FRONTDOOR point. A boundary/affine specialization or relation-persistence bridge is still required to transfer an S08 result to the canonical P_ADMISSION relation.

## 8. Required additional bridge packages

### B-PNT-01: P_ADMISSION_PNT_DAI_MOMENT_INTERTWINER
Prove the exact Lean identity:
  pGradientMomentCombination(D,P,s)
    = PFunctional(P,h_s^D).

### B-PNT-02: P_ADMISSION_MANGOLDT_HVR_RESOLVENT
Construct the μ_Λ moment/HVR interface and prove:
  PNT_DAI -> R_(P,Λ)(w)=0 on |w|<1.

### B-PNT-03: PNT_DAI_S05_PRIME_POLE_INTERTWINER
Prove the common b_P coefficient identity and the prime-pole residue transfer.

### B-PNT-04: FDSP2_TO_OZDI_PRIME_ROW_TRANSFER
Optionally derive the OZDI PrimeRowsIndependent interface from the FDSP₂ prime-row theorem using FDSP2PrimeRowSlice.SelectedSliceWeightIdentity. That selected-slice coefficient identity remains an explicit obligation; do not treat the donor theorem alone as a completed transfer.

### B-PNT-05: S08_TO_CANONICAL_P_ADMISSION_SPECIALIZATION
If the project wants S08 to contribute to the fixed OZDI receiver, prove a valid affine/boundary specialization and relation-persistence theorem. The fact that Z_(k,m) is the constant term of a code expansion does not imply it is attained at an admissible carrier point.

## 9. Corrected status ledger

| Item | Status |
|---|---|
| P_ADMISSION/PNT-DAI gradient identity | Exact by unfolding; source bridge not yet added |
| Mangoldt-weighted measure formula | Derived on paper |
| P-gradient Mellin/HVR representation | Derived on paper; Lean adapter pending |
| Common b_P coefficient sequence | Exact source-level identity |
| PNT-DAI -> Dirichlet coefficient zero | Present in generic receiver; historical prefix pass |
| Prime predecessor -> minimal gradient contradiction | Present in generic receiver; historical prefix pass |
| Direct JointClosure using one CX | Source present; native verification UNKNOWN |
| JointPrimeRows.lean derivation of PrimeRowsIndependent | Source present; native verification UNKNOWN |
| CX_PNT_DAI_iff_OZDI | Source theorem present; native verification UNKNOWN for Joint* closure |
| CX_PNT -> CX_PNT_DAI | OPEN analytical frontier |
| External AHVR zero-counting realization of μ_Λ | OPEN integration bridge |
| S08 -> canonical numerical OZDI relation transfer | OPEN; not implied by perfect-family independence |

## 10. Critical evidence and logic boundaries

1. CX_PNT_DAI is not classical RH/PNT. It is the relation-sensitive annihilation condition and is source-claimed equivalent to OZDI by JointConsequences.
2. The generic conditional receiver's historical native pass does not prove CX_PNT_DAI.
3. The newer Joint* direct route is not covered by that old prefix pass.
4. canonicalPrincipalMomentData is defined directly by the von-Mangoldt Dirichlet series. It is not yet identified with the external AHVRPrimeMoments/zero-counting source instance.
5. The canonical GP measure, code-dependent S02 measures, and Mangoldt-weighted μ_Λ are three distinct objects.
6. Finite GP/HVR Riesz compatibility does not prove relation persistence or relation elimination.
7. No unconditional OZDI conclusion is claimed.

The correct next target is B-PNT-01/B-PNT-02 as an exact P-functional/Mangoldt-HVR interface, while independently auditing the Joint* direct receiver on the authorized native worker. The substantive analytical goal remains to derive CX_PNT_DAI from explicit upstream assumptions without assuming OZDI or coefficient vanishing.

No source compilation, worker submission, or evidence promotion is claimed by this merged-spine document.


## Discrete shift receiver refinement

CORRECTION: At s=2a the signed principal moment is a derivative of −ζ′/ζ. Write M_P(2a) for its gradient pairing and D_P(a) for the ordinary ζ-derivative pairing. Vanishing of one entire finite block implies vanishing of the other through a proved change of coordinates. Pointwise equality of the entries would be false.

For each k in the support fill all orders through M_k=max{m:(k,m)∈I} with zero coefficients in the gaps. Use d*=Σ_k(M_k+1) positive shifts, for example 1,…,d*. The ordinary and Mangoldt response matrices on that padded support are both invertible by the sign-change proof in [Principal circle measure and finite shift transfer](AHVR_PRINCIPAL_CIRCLE_AND_FINITE_SHIFT_TRANSFER.md), §1. Thus D=V₁V_Λ⁻¹M. Either zero block forces the evaluated gradient to vanish. The open implication is P(Z)=0 ⇒ M_P(2a)=0 for the selected shifts.

### Finite shift-block receiver

For each finite support I with d coordinates, tail shift totality selects only d shifts a₁,…,a_d≥1 such that A_I[j,i]=ζ^(m_i)(2k_i+2a_j+3) is invertible. The response vector is A_I g_P. Thus the actual AHVR receiver can be support-dependent and finite: prove D_P(a_j)=0 for these d shifts, then invert A_I. No uniform shift bound or first-d-consecutive-shifts determinant is needed. See [PNT_DAI_DISCRETE_SHIFT_ADMISSION.md](PNT_DAI_DISCRETE_SHIFT_ADMISSION.md), Section 8.


## P_ADMISSION Zariski-tangent interpretation and finite AHVR detector

Two new focused derivations sharpen the terminal bridge:

- [P_ADMISSION_ZARISKI_TANGENT_SHIFT_CRITERION.md](P_ADMISSION_ZARISKI_TANGENT_SHIFT_CRITERION.md) identifies the discrete PNT-DAI condition with membership of every positive arithmetic shift vector in the Zariski tangent space of the exact polynomial relation ideal. Since the shift tail spans every finite coordinate block, this is equivalent to the relation ideal being zero, hence OZDI. This explains the conditional equivalence; it does not prove the tangent-membership premise.
- [PNT_DAI_AHVR_FINITE_SHIFT_DETECTOR.md](PNT_DAI_AHVR_FINITE_SHIFT_DETECTOR.md) expresses the support-dependent invertible shift matrix entrywise through principal AHVR zero-resolvent logarithmic jets, Bell-polynomial reconstruction of completed-zeta derivatives, and explicit gamma/pole corrections. Only finitely many real AHVR evaluations are required per finite polynomial support.

The exact remaining problem is now geometrically isolated: prove that the selected shift directions lie in the arithmetic Zariski tangent space, either by constructing them as actual relation-preserving P_ADMISSION tangents or by a separate relation-sensitive AHVR theorem. Positivity, invertibility and the principal zero-resolvent representation do not establish this annihilation.


## 11. Channel correction: ordinary zeta shifts versus Mangoldt moments

The ordinary shift family
  S^a Z(k,m)=zeta^(m)(2k+2a+3)
belongs to the PFA coefficient generating function:
  D_P^PFA(a)=sum_(k,m)g_(k,m)S^a Z(k,m),
  H_P(z)=sum_(a>=0)D_P^PFA(a)z^a
        =sum_(n>=1)b_P(n-1)/(1-z/n^2).

The PNT-DAI moment family is different:
  D.moment(m,s)=sum_n Lambda(n)(log n)^m n^(-s),
so
  (-1)^mD.moment(m,s)=L^(m)(s),
  L=-zeta'/zeta,
not zeta^(m)(s).

Accordingly the PNT-DAI test vector is
  v_s^D(k,m)=L^(m)(s+2k+3),
and its response is the Mangoldt-weighted transform
  M_P(s)=sum_n Lambda(n)b_P(n-1)n^(-s).

The two channels share the same evaluated gradient and b_P, but
ordinary PFA shifts have no Lambda weight, while PNT-DAI moments do.
The completed-zeta/AHVR logarithmic-derivative bridge applies to
the PNT-DAI family; the ordinary zeta-shift receiver requires the
corresponding completed-zeta derivative jets and explicit
archimedean factors. Do not identify these providers termwise.

The finite ordinary shift-block source interface is:
  FDSN_OZDI_TRANSFER.PreLean.DAI.AHVRFiniteShiftBlockReceiver.
It consumes a support-specific shift-separation certificate and
proves gradient recovery from finitely many ordinary PFA shift
responses. The arithmetic existence of the certificate is supplied
by the on-paper shift-tail totality argument; relation-sensitive
vanishing of the selected responses remains open.

This correction supersedes any reading of the discrete-shift
dossier that equates von-Mangoldt moments directly with ordinary
zeta derivatives.


## AHVRPNT → RR → Herglotz attachment

The KGRH branch contains a second spectral route worth connecting: the AHVRPNT germ moments a_j are mapped by a lower-triangular coefficient matrix T to normalized RR coefficients r_n=Σ_(j≤n)T_(n,j)a_j. At each scale 0<rho<1, an RR Herglotz measure on the unit circle has moments ∫z^n dν_rho=rho^n r_n; its finite mass yields subexponential RR coefficient growth. The existing HVR transport files attempt to construct this circle measure as a phase/pushforward readout of the positive [0,1] HVR measure.

For P_ADMISSION, the proposed attachment is the inverse-transpose dual: express a selected PNT-DAI response as c+λ·a, then, if each finite triangular truncation T_N has nonzero diagonal, rewrite it as c+(T_N^{-T}λ)·r. The RR Herglotz measure then represents finite truncations as circle pairings. This is a genuine potential bridge from the P-functional to the RR spectral space.

Critical gaps: the current RR structure states lower triangularity but not nonzero diagonal or inverse bounds; the KGRH attachment requires modulus L≥2 whereas canonical PNT-DAI is the principal modulus-one slice; the infinite P-dependent circle pairing needs uniform tail control. Most importantly, Herglotz positivity/growth does not imply relation-sensitive annihilation P(Z)=0 ⇒ PFunctional(P,v_s)=0. The RR branch can supply analytic regularity and a spectral pairing, but a separate relation-persistence/annihilation theorem remains necessary. Detailed audit: [P_ADMISSION_AHVRPNT_RR_HERGLOTZ_INTERTWINER.md](P_ADMISSION_AHVRPNT_RR_HERGLOTZ_INTERTWINER.md).


## RR source audit and corrected next step

The existing AHVRPNT-to-RR structure supplies only a free lower-triangular matrix T and the identity r=Ta. It does not supply a nonzero diagonal, finite inverse, explicit construction, or inverse bounds; T=0 and r=0 satisfy the current fields. The RR Herglotz measure and HVR phase transport are also supplied as explicit existence/identity fields. Therefore the inverse-transpose dual formula remains conditional, not a consequence of the present source.

A second obstruction is the Cayley radius: the AHVRPNT germ moment expansion is initially valid only for |w|<1/3, while the PNT-DAI shifts map to w(s) approaching 1. The full-disk analytic extension is itself downstream of the RR/HVR growth route, so the Taylor coefficient readout cannot be used at those shifts before that extension is proved. In addition, the KGRH RR slice requires modulus L≥2, whereas PNT-DAI uses the principal modulus-one zeta data.

Section 62 of the [register](PNT_DAI_OZDI_CONDITIONAL_CLOSURE_B-TIER.txt) now derives the symmetric RR coefficient formula. Its triangular coordinates are odd moments. On corrected Cayley data row n uses entries through order 2n. Connecting this calculation to the free fields of the progression package still requires a source theorem. Full audit: [AHVRPNT_RR_P_ADMISSION_INTERFACE_AUDIT.md](AHVRPNT_RR_P_ADMISSION_INTERFACE_AUDIT.md).

## Principal character and the two finite readouts

[Principal circle measure and finite shift transfer](AHVR_PRINCIPAL_CIRCLE_AND_FINITE_SHIFT_TRANSFER.md) constructs a separate circle measure from the principal CharacterWitness. Its Chebyshev transform has explicit nonzero diagonal and inverse rows of absolute sum one. For every fixed finite block the circle pairing for M_P has a geometric tail estimate. The ordinary ζ entries can also be recovered from ξ and its logarithmic derivative via the Bell recurrence. Neither construction uses an inverse for the unspecified KGRH matrix.

The new opt-in source candidates are [AHVRPrincipalXiJets.lean](../Irrationality-operator/FDSN_OZDI_TRANSFER/PreLean/DAI/AHVRPrincipalXiJets.lean) and [AHVRPrincipalWitnessJets.lean](../Irrationality-operator/FDSN_OZDI_TRANSFER/PreLean/DAI/AHVRPrincipalWitnessJets.lean). The latter consumes a principal witness and the separate vanishing and detector hypotheses. Native verification remains open.

The principal witness also gives the probability law (H) of register §62.7 by grouping equal squared ordinates and reading the residues of ξ′/ξ. The circle-to-RR formula uses through moment 2n+1 for symmetric row n and retains the archimedean correction. See §§2.1 and 3.1 of the principal calculation. The flexible target of register §65 still asks for one vanishing ordinary or weighted response at some positive shift for each nonzero rational relation, with both choices allowed to depend on the relation.
