# PNT_DAI_AHVR_FINITE_SHIFT_DETECTOR

**Parent:** PNT_DAI_DISCRETE_SHIFT_ADMISSION.
**Provider:** principal AHVR CharacterWitness / completed-zeta logarithmic response.
**Target:** explicit finite matrix realization of the support-dependent shift detector.
**Status:** exact entrywise representation on paper, conditional on the principal AHVR source identity and its summability hypotheses. No relation-sensitive vanishing is proved.
**Classification:** formalization-ready provider interface; not an admission theorem.

## 1. Finite arithmetic detector

Let I={(k_i,m_i):1≤i≤d} be a finite set of distinct coordinates. Define
  S^a Z(k_i,m_i)=ζ^(m_i)(2k_i+2a+3).

The shift-tail totality theorem gives:
  span_C{S^a Z|_I:a≥1}=C^I.

Therefore choose support-dependent shifts:
  1≤a_1<...<a_d
such that
  A_I[j,i]=ζ^(m_i)(s_(i,a_j)),
  s_(i,a)=2k_i+2a+3,
is invertible.

For the evaluated P-gradient g_i=(∂_iP)(Z):
  D_P(a_j)=Σ_i A_I[j,i]g_i.
Hence
  A_I g=(D_P(a_j))_j.
The finite receiver is:
  (∀j, D_P(a_j)=0) -> g=0.

The existence of A_I is unconditional on paper. Its entries are real-axis zeta derivative values at finitely many explicitly selected integer shifts.

## 2. Principal AHVR entry representation

Let Xi denote the completed Riemann xi function. For real s>1 put
  α=s-1/2>0.

The principal CharacterWitness supplies:
  q_1(α)=Xi'(s)/Xi(s)
        =α Σ_γ mult(γ)/(α²+γ²),
with the exact paired/multiplicity convention and reference summability from the source.

For r≥1 define
  q_r(α)=d^(r-1)/dα^(r-1) q_1(α).

Then:
  Xi^(r)(s)/Xi(s)=B_r(q_1(α),...,q_r(α)),
where B_r is the complete exponential Bell polynomial, with B_0=1.

Write
  g(s)=2π^(s/2)/(s(s-1)Γ(s/2)),
so ζ(s)=g(s)Xi(s). Leibniz gives:
  ζ^(m)(s)
    =Σ_(r=0)^m binom(m,r)
       g^(r)(s) Xi^(m-r)(s)
    =g(s)Xi(s) Σ_(r=0)^m binom(m,r)
       [g^(r)(s)/g(s)]
       B_(m-r)(q_1(α),...,q_(m-r)(α)).

Thus every finite detector entry is explicitly:
  A_I[j,i]
   =g(s_(i,a_j))Xi(s_(i,a_j))
      Σ_(r=0)^(m_i) binom(m_i,r)
       [g^(r)/g](s_(i,a_j))
       B_(m_i-r)(q_1(α_(i,a_j)),...,q_(m_i-r)(α_(i,a_j))),
where
  α_(i,a_j)=s_(i,a_j)-1/2=2k_i+2a_j+5/2.

All factors are real on s>1. The source's zero multiplicities and paired ordinates must be preserved; no unpaired formal sum is substituted for the actual CharacterWitness.

## 3. Finite AHVR response matrix

Define the AHVR response matrix \(\mathcal A_I^{AHVR}\) by the right-hand side of §2:
  \mathcal A_I^{AHVR}[j,i] := AHVRJet(m_i,s_(i,a_j)).

The principal source identity proves entrywise:
  \mathcal A_I^{AHVR}=A_I.

Consequently:
  det(\mathcal A_I^{AHVR}) ≠ 0.

For a finite relation P supported on I:
  D_P(a_j)
    =Σ_i g_i \mathcal A_I^{AHVR}[j,i].

Therefore the exact finite AHVR receiver interface is:
  [D_P(a_j)=0 for j=1,...,d]
    -> \mathcal A_I^{AHVR} g=0
    -> g=0.

This is a finite-dimensional representation and inversion theorem. It avoids any need to construct an infinite-dimensional AHVR Hilbert-space completion for this receiver.

## 4. What this closes

On the provider side, the following are now explicit:
- finite support I and its dimension d;
- existence of d positive integer shifts;
- exact determinant nonvanishing by arithmetic shift-tail totality;
- exact principal AHVR formula for every matrix entry;
- finite matrix inversion recovering the evaluated gradient.

The AHVR matrix is not merely positive semidefinite: it is the same invertible arithmetic matrix A_I, expressed in zero-resolvent coordinates.

## 5. What remains open — no logical shortcut

The finite AHVR representation does not prove:
  P(Z)=0 -> D_P(a_j)=0.

The equality
  D_P(a_j)=∇P(Z)·S^(a_j)Z
is a definition of the directional response. A polynomial vanishing at one point does not imply its gradient annihilates arbitrary directions at that point.

Likewise, positive definiteness or invertibility of the detector matrix proves that vanishing responses force a zero gradient; it does not force the responses to vanish.

The missing statement remains:
  PNT_DAI_AHVR_DISCRETE_SHIFT_TRANSFER:
    Relation(P) + independently specified analytical hypotheses
      -> D_P(a_j)=0 for the selected shifts.

For all finite relations, this transfer is equivalent in strength to OZDI. It must not be presented as a consequence of the principal AHVR representation alone.

## 6. The relation-persistence alternative

An actual deformation Z(ε) preserving P(Z(ε))=0 and satisfying
  Z'(0)=S^(a_j)Z
would imply D_P(a_j)=0 by the chain rule.

But neither such a deformation nor relation persistence is currently constructed. P_ADMISSION's existing PAdmissionNode has a tangent field and Gram representation as supplied witness data; it does not prove that the selected arithmetic shift vector is an admissible tangent.

The next geometric question is therefore whether the admissible tangent space at a P-admission node contains the selected finite shift block, and whether the relation ideal is invariant along the corresponding local deformation. Both are open.

## 7. Lean module boundary

Recommended module:
  FDSN_OZDI_TRANSFER/PreLean/DAI/FiniteAHVRShiftDetector.lean

The module should import the principal CharacterWitness theorem and the shift-tail totality theorem, and expose:
- principalXiLogJet;
- completedZetaDerivativeFromAHVR;
- finiteShiftDetectorMatrix;
- finiteShiftDetectorMatrix_eq_arithmetic;
- finiteShiftDetectorMatrix_invertible;
- gradient_eq_zero_of_selected_AHVR_responses.

Do not include a theorem from P(Z)=0 to selected-response vanishing unless its independent hypotheses are explicit. Do not register this as a default Lake target before resolving the existing package-root and toolchain boundary.

## 8. Evidence boundary

Derived on paper:
- finite support-dependent invertible shift block;
- entrywise principal AHVR reconstruction;
- exact matrix identity and finite gradient recovery.

Open:
- native import resolution and verification of the PreLean adapters;
- actual tangent realization of selected shift vectors;
- relation persistence or independent analytical response annihilation;
- upstream derivation of CX_PNT_DAI from the selected classical RH/PNT/AHVR assumptions.

No compilation, worker submission, or evidence promotion is claimed.


## 9. Explicit shifts and source attachment

[Principal circle measure and finite shift transfer](AHVR_PRINCIPAL_CIRCLE_AND_FINITE_SHIFT_TRANSFER.md) proves that any d* distinct positive shifts suffice for both the ordinary and weighted matrices, with d*=Σ_k(1+max{m:(k,m)∈I}). Fill gaps in derivative orders by zero coefficients. This gives a concrete first block 1,…,d* and a matrix formula converting its two response vectors. The bound can exceed |I|.

[AHVRPrincipalXiJets.lean](../Irrationality-operator/FDSN_OZDI_TRANSFER/PreLean/DAI/AHVRPrincipalXiJets.lean) and [AHVRPrincipalWitnessJets.lean](../Irrationality-operator/FDSN_OZDI_TRANSFER/PreLean/DAI/AHVRPrincipalWitnessJets.lean) are the current source candidates for §7. The witness adapter consumes the detector and vanishing hypotheses. The determinant argument is still on paper.

---

[DAI overview](README.md) · [Unified register](PNT_DAI_OZDI_CONDITIONAL_CLOSURE_B-TIER.txt#L6375) · [P-admission and GP/HVR](PNT_DAI_P_ADMISSION_GP_HVR_MERGED_SPINE.md)
