# P_ADMISSION_GP_HVR_COMPATIBILITY

**Strategic anchor:** P_ADMISSION (frozen separately).
**Bridge target:** P_ADMISSION_GP_HVR_COMPATIBILITY.
**Package relation:** external attachment to frozen S02–S04; no S01–S08 interface is changed.
**Status:** finite-dimensional on-paper compatibility theorem derived, conditional only on the existing GP strict-Gram cutoff and the exact S02 q=0 measure identity. Lean formalization pending.
**Classification:** A-Tierable-potential bridge; not AX/BX and not a proof of global P-closure.

## 1. The exact attachment

The secondgen P-functional uses finite coordinates
  I ⊂ ℕ×ℕ, i=(k,m),
with features
  φ_(k,m)(N)=N^(-2k)(-log N)^m
and canonical GP Gram
  K⁰_I(M)[i,j]
    = Σ_(N≤M) N^(-3) φ_i(N)φ_j(N).

The frozen S02 q=0 measure is
  μ_(c,0)=Σ_(N≥1) A_c(N^(-2)) N^(-3) δ_(N^(-2)),
where
  A_c(t)=1+Σ_(r≥0) a_r t^(r+1),
  a_r=c(r)/denom(b,r+1) ≥ 0.

The corresponding code-weighted finite Gram is
  Kᶜ_I(M)[i,j]
    =Σ_(N≤M) A_c(N^(-2)) N^(-3) φ_i(N)φ_j(N).

This is the P-admission Gram lifted from the S02 measure. It is not identical to the canonical unweighted GP Gram K⁰.

## 2. S03 HVR realizes the code-weighted Gram as a block-Hankel moment matrix

Let
  M_I={m : ∃ k, (k,m)∈I}
and take the trivial character channel. Define the finite-channel vector
  v_N=( (-log N)^m )_(m∈M_I).

The S03 q=0 matrix-valued measure is
  𝕄_(c,I)=Σ_(N≥1) A_c(N^(-2))N^(-3)
             v_N v_N* δ_(N^(-2)).

For s≥0, write its moment matrix
  H_s[m,r]=∫ t^s d𝕄_(c,I)[m,r]
          =Σ_(N≥1) A_c(N^(-2))N^(-3-2s)
                    (-log N)^(m+r).

Then for i=(k,m), j=(ℓ,r),
  Kᶜ_I[i,j]=H_(k+ℓ)[m,r].

Thus Kᶜ_I is exactly the finite block-Hankel lift of the S03 matrix-moment sequence. If
  J_(c,I)(w)=∫(1-wt)^(-1)d𝕄_(c,I)(t)
            =Σ_(s≥0)H_s w^s,
then
  Kᶜ_I[(k,m),(ℓ,r)]
    =[w^(k+ℓ)] J_(c,I)(w)[m,r].

This is the concrete S03→P-admission attachment. It uses the q=0 derived measure; higher q measures remain available for the S01–S04 mixed-jet family but are not needed to define this base P Gram.

## 3. Strict positivity is inherited from canonical GP

For a real coefficient vector x=(x_i)_(i∈I),
  xᵀ(Kᶜ_I(M)-K⁰_I(M))x
   =Σ_(N≤M) (A_c(N^(-2))-1)N^(-3)
        (Σ_(i∈I)x_i φ_i(N))²
   ≥0,
because A_c(t)≥1 on [0,1].

Therefore
  Kᶜ_I(M) ⪰ K⁰_I(M).

The existing GP_STRICT_GRAM derivation gives, for each finite I, a cutoff M₀(I) such that K⁰_I(M) is positive definite for every M≥M₀(I). Hence
  M≥M₀(I) ⇒ Kᶜ_I(M) is positive definite.

No new rank theorem is required for the code-weighted HVR Gram. The same canonical cutoff works.

This is stronger than merely proving nonnegativity of the S03 matrix measure: it proves strict positivity of the finite block-Hankel Gram used by P-admission.

## 4. The P-functional has two compatible Riesz representatives

Let
  g_i=(∂P/∂X_i)(Z) ∈ ℂ,
and
  𝔓_P(h)=Σ_(i∈I)g_i h_i.

Choose M≥M₀(I). Both K⁰_I(M) and Kᶜ_I(M) are real symmetric positive definite. Extend them complex-bilinearly, matching the existing PFunctional convention gᵀh (not a Hermitian convention).

Define
  r₀=(K⁰_I(M))^(-1)g,
  r_c=(Kᶜ_I(M))^(-1)g.

Then for every complex tangent h,
  𝔓_P(h)
    =r₀ᵀK⁰_I(M)h
    =r_cᵀKᶜ_I(M)h.

The representatives are unique in their respective Gram geometries and are related by
  r_c=(Kᶜ_I(M))^(-1)K⁰_I(M)r₀.

Consequently the same finite P-functional is represented both in the canonical GP geometry and in the code-dependent S03/HVR geometry. The representation changes covariantly with the Gram operator; the P-functional itself does not change.

## 5. Frozen bridge theorem

The target theorem should be named
  pAdmissionFunctional_hvrBlockHankelRiesz.

Inputs:
- a finite coordinate set I;
- a finite polynomial P supported on I and its evaluated gradient g;
- an admissible code c, hence A_c(t)≥1;
- a cutoff M≥M₀(I) from GP_STRICT_GRAM.

Outputs:
1. the q=0 S03 matrix-moment sequence H_s;
2. the exact block-Hankel identity Kᶜ[i,j]=H_(k+ℓ)[m,r];
3. strict positive definiteness of Kᶜ;
4. the unique HVR-block-Hankel Riesz vector r_c;
5. the identity 𝔓_P(h)=r_cᵀKᶜh for every complex tangent h;
6. the transport identity from the canonical GP Riesz vector r₀.

The theorem is finite-dimensional. It does not require the arithmetic relation P(Z)=0 for the Riesz representation identity itself; that relation identifies which polynomial gradients are relevant to the P-admission program.

## 6. Important boundaries

This bridge establishes compatibility of the same P-functional with two finite Gram geometries. It does NOT establish:

- that the P-functional equals an FDSP₂ deformation derivative for an actual admissible deformation;
- that a numerical relation P(Z)=0 persists along such a deformation;
- that the HVR Riesz vector is an AHVRPNT eigenvector or test-function;
- an infinite-dimensional Riesz representative without uniform boundedness/consistency;
- elimination of the arithmetic relation ideal;
- global P-closure, differential-algebraic independence, or OZDI.

In particular, finite Gram positivity and a nonzero Riesz representative do not contradict P(Z)=0. Relation persistence or a separate faithful specialization theorem is still needed for relation elimination.

## 7. Lean integration plan

Do not change the frozen S03 interface. Add an adapter in the external P-admission branch:

1. hvrMomentMatrix: finite matrix of S03 q=0 moment coefficients.
2. pGram_eq_hvrBlockHankel: unfold both sums and identify the (k+ℓ)-moment.
3. weightedGram_ge_canonical: prove the difference quadratic is a sum of nonnegative terms.
4. weightedGram_posDef_of_canonical: reuse the exact GP cutoff M₀(I).
5. weightedRieszVector: use finite matrix inversion over ℝ, then extend the matrix bilinearly to ℂ.
6. pFunctional_eq_hvrGramPairing: prove the Riesz identity.
7. canonical_to_hvr_riesz_transport: establish r_c=K_c⁻¹K₀r₀.

The current PAdmissionNode uses the canonical Secondgen.GP.gramPairing. Keep it unchanged. Introduce a separate HVR-compatible node/adapter so the two Gram geometries remain explicit rather than silently replacing the existing field.

## 8. Evidence boundary

The identities and finite-dimensional proof are complete on paper, conditional on the existing GP strict-Gram cutoff and the S02 measure definition. The source PAdmissionNode currently carries its positivity and Riesz representation as witness fields; this document does not claim that they have been constructively replaced.

No Lean compilation, worker submission, kernel verification, or evidence promotion is claimed.
