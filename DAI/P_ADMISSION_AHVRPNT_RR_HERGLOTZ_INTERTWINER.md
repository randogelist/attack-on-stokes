# P_ADMISSION_AHVRPNT_RR_HERGLOTZ_INTERTWINER

**Target:** connect the P_ADMISSION / PNT-DAI finite gradient functional to the existing AHVRPNT → RR triangular transform → scale-wise Herglotz representation.
**Source branch:** attack-on-zeta/ODD_ZETA_SERIOUS_CANDIDATE_KGRH/Spine.
**Status:** source-inspected candidate architecture; exact finite duality formula derived conditionally on a genuinely invertible triangular coefficient map. The current Lean structure does not yet supply that invertibility.
**Classification:** A-Tierable-potential bridge. Not a proof of PNT-DAI admission or OZDI.

## 1. Existing AHVRPNT → RR → Herglotz chain

The source file AHVRPNT_KGRH_RR_Herglotz.lean defines:
- an AHVRPNT germ moment sequence a_j=A.moment(j);
- normalized RR coefficients r_n=I.rrCoeff(n);
- a lower-triangular matrix T_nj=I.matrix(n,j);
- the coefficient identity r_n=Σ_(j≤n) T_nj a_j.

Thus, in sequence notation:
  r=T a
with T lower triangular.

At each scale 0<rho<1, KGRHRRScaleHerglotz asks for a measure nu_rho on the unit circle satisfying:
  ∫ z^n d nu_rho(z)=rho^n r_n,
and
  |∫z^n d nu_rho|≤mass_rho.

The source proves:
  all-scale RR Herglotz representation -> r_n is subexponential.

The HVR transport files attempt to construct nu_rho as a pushforward/phase readout of an existing positive HVR measure on [0,1]. The exact scaled-moment identity is an explicit field; it is not inferred from positivity alone.

The native HVR variant reads its phase from the argument of HVRPositiveResolvent, but its exact scaled RR identity is also an explicit attachment obligation.

## 2. P_ADMISSION / PNT-DAI side

For a finite polynomial relation P(Z)=0, let
  g_i=(∂_iP)(Z), i=(k,m),
  Z_(k,m)=ζ^(m)(2k+3).

The P-functional is
  PFunctional(P,h)=Σ_i g_i h_i.

For canonical principal Mangoldt moments:
  v_s(k,m)=(-1)^m D.moment(m,s+2k+3)
          =(-ζ'/ζ)^(m)(s+2k+3).

The PNT-DAI response is:
  M_P(s)=Σ_i g_i v_s(i)=PFunctional(P,v_s).

The finite shift detector uses s=2a and the values
  D_P(a)=Σ_i g_i ζ^(m_i)(2k_i+2a+3).

CORRECTION: M_P(2a) is linear in the completed logarithmic jets and their explicit corrections. The ordinary D_P(a) uses the ξ normalization and the Bell recurrence. On a padded finite support their full response vectors satisfy D=V₁V_Λ⁻¹M by [Principal circle measure and finite shift transfer](AHVR_PRINCIPAL_CIRCLE_AND_FINITE_SHIFT_TRANSFER.md), §1. This change of coordinates requires the entire block.

## 3. Required coefficient-level bridge

Suppose, for one fixed AHVRPNT parameter slice, the PNT-DAI test response can be written as a convergent linear functional of the AHVRPNT germ coefficients:
  M_P(2a)=c_(P,a)+Σ_(j≥0) λ_(P,a,j) a_j.

Here c_(P,a) includes the explicit prime-power, gamma, pole and Cayley-centering corrections from AHVRPNTAttachment.lean. The weights λ are obtained by differentiating/evaluating the germ at the relevant Cayley points; for a Taylor jet at w₀ they contain factors of the form
  (j+1)_r w₀^(j+1-r).

To transport this functional to RR coordinates, a finite truncation is needed. Let T_N=(T_nj)_(0≤n,j≤N). If:
1. T_nj=0 for j>n (lower triangular);
2. every diagonal entry T_nn is nonzero;
then T_N is invertible and:
  a_[0,N]=T_N^(-1) r_[0,N].

Therefore:
  c+λ_[0,N]^T a_[0,N]
    =c+(T_N^(-T)λ_[0,N])^T r_[0,N].

The transformed finite dual weight is:
  eta_(P,a,N)=T_N^(-T)lambda_(P,a,[0,N]).

This is the exact finite-dimensional dual intertwiner. It is the natural way to make P_ADMISSION act on RR coefficients rather than directly on the AHVRPNT coefficients.

For the infinite response, one must additionally prove:
- convergence of the AHVR Taylor functional;
- compatibility of the finite inverses as N increases;
- a uniform/weighted bound on T_N^(-T)lambda_(P,a,N);
- vanishing of the truncation tail when paired with r;
- exact convergence of the correction term c_(P,a).

Lower triangularity alone is insufficient: the current AHVRPNTKGRHRRIntertwiner structure has no diagonal-nonzero or finite inverse field. Its current coefficient identity therefore does not yet license this inverse-dual formula.

## 4. How Herglotz enters the P-functional

If the inverse-dual transform is established, then:
  M_P(2a)=c_(P,a)+lim_(N→∞)Σ_(n≤N)eta_(P,a,N,n)r_n.

At scale rho, the RR Herglotz measure gives:
  rho^n r_n=∫_T z^n d nu_rho(z).

Thus each finite truncation becomes:
  Σ_(n≤N)eta_n r_n
    =∫_T Σ_(n≤N)eta_n rho^(-n)z^n d nu_rho(z).

This represents the P-functional response as a circle-measure pairing with a finite analytic polynomial. Passing to the limit requires a uniform integrability or Hardy-space bound for:
  Q_(P,a,N,rho)(z)=Σ_(n≤N)eta_(P,a,N,n)rho^(-n)z^n.

This is the proposed P_ADMISSION → AHVRPNT → RR → Herglotz intertwiner.

Important: the measure nu_rho is positive, but the P-dependent polynomial Q need not be nonnegative. Positivity gives a norm bound and a quadratic form; it does not force the linear P-functional pairing to vanish.

## 5. Relation to the existing finite GP Riesz vector

P_ADMISSION already has a finite GP Gram K_GP and a covector g=∇P(Z), with a supplied Riesz representation witness:
  g^T h = r_GP^T K_GP h.

The RR-Herglotz construction would provide a second, spectral representation of selected AHVRPNT coefficient readouts. To identify the two Riesz representatives, one needs an explicit map:
  U_N : finite GP tangent coordinates -> finite RR coefficient/test coordinates
and a pairing identity:
  r_GP^T K_GP h
    = ∫_T Q_(h,rho)(z) d nu_rho(z)
(or the exact finite truncation version).

No such U_N or pairing identity exists in the inspected source declarations. Do not equate K_GP with the RR Toeplitz moment matrix, the AHVR zero-counting measure, or the S03 code-dependent HVR Gram without proving the map.

## 6. Parameter mismatch that must be resolved

The current AHVRPNTKGRHAttachmentSlice k L requires L.modulus_ge_two : 2≤L. The PNT-DAI canonical receiver in this branch uses the principal zeta/Mangoldt moments, i.e. the modulus-one principal character.

Therefore the KGRH RR attachment is not directly an instance of the PNT-DAI principal slice. A bridge must either:
- prove a compatible modulus-one principal RR slice;
- derive the principal zeta response from a finite combination of admissible modulus-L character/progression slices with exact local-factor corrections;
- or use the general AHVRPNT principal CharacterWitness directly and construct a separate RR transform for it.

No L≥2-to-L=1 specialization is assumed.

## 7. Critical logical boundary: Herglotz does not close relation admission

The RR Herglotz representation yields subexponential growth of the normalized RR coefficients. To transfer that growth back to the original progression germ requires quantitative inverse control or an independent analytic identity. Triangularity alone gives neither.

This is a strong analytic extension/regularity result. It does not imply:
  P(Z)=0 -> PFunctional(P,v_s)=0.

The latter is the relation-sensitive Zariski-tangent admission and is equivalent in strength to OZDI when required for all relations and all finite shift tests.

To derive it, one still needs either:
- an actual relation-preserving P_ADMISSION deformation whose tangent is the AHVR/RR test direction; or
- a separate theorem converting the numerical relation into a zero pairing against the Herglotz spectral polynomial.

A positive Herglotz measure alone cannot supply this cancellation.

## 8. Proposed package interfaces

Keep the existing RR branch unchanged and add a DAI-side adapter:
  DAI/P_ADMISSION_AHVRPNT_RR_HERGLOTZ_INTERTWINER.md

Candidate formal endpoints:
- AHVR_RR_TriangularDiagonalNonzero
- AHVR_RR_FiniteInverse
- PFunctional_AHVR_GermReadout
- PFunctional_RR_DualTransportFinite
- PFunctional_RR_HerglotzPairing
- PFunctional_RR_LimitReadout
- P_ADMISSION_AHVR_RR_ParameterOneSpecialization

The first two are prerequisites for the finite dual transform. The last is required before importing the current KGRH RR package into the principal PNT-DAI receiver.

## 9. Evidence boundary

Source-inspected:
- AHVRPNT germ/moment structure and arithmetic reconstruction;
- lower-triangular AHVRPNT-to-RR coefficient identity;
- scale-wise unit-circle Herglotz moment representation;
- HVR [0,1] to circle phase-transport contract;
- subexponential RR coefficient theorem;
- KGRH receiver consuming the actual normalized RR coefficients.

Derived on paper:
- finite inverse-transpose dual transport of a P-functional, conditional on nonzero triangular diagonal;
- Herglotz circle-pairing representation of finite transformed P-functional readouts.

Open:
- diagonal nonvanishing and quantitative inverse bounds for the actual RR intertwiner;
- explicit P-dependent Taylor/germ readout coefficients and convergence;
- uniform limit from finite RR pairings;
- modulus-one principal specialization or exact progression combination;
- GP-Riesz to RR-Herglotz pairing identity;
- relation-sensitive annihilation.

No Lean compilation, worker submission, or evidence promotion is claimed.


## 10. Separate principal construction

[Principal circle measure and finite shift transfer](AHVR_PRINCIPAL_CIRCLE_AND_FINITE_SHIFT_TRANSFER.md), §§2–5, derives a conductor-one circle measure, a Chebyshev change of basis and its inverse, the scaled measures, and a convergent weighted pairing. Those results concern the principal witness directly. The progression package obligations in §9 still apply to its own coefficients.

---

[DAI overview](README.md) · [Unified register](PNT_DAI_OZDI_CONDITIONAL_CLOSURE_B-TIER.txt#L6375) · [P-admission and GP/HVR](PNT_DAI_P_ADMISSION_GP_HVR_MERGED_SPINE.md)
