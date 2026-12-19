# AHVRPNT_RR_P_ADMISSION_INTERFACE_AUDIT

**Purpose:** determine whether the existing AHVRPNT → RR → Herglotz branch can supply the missing PNT-DAI/P_ADMISSION spectral bridge.
**Source:** attack-on-zeta/ODD_ZETA_SERIOUS_CANDIDATE_KGRH/Spine.
**Status:** source-level audit. The current RR structures are witness-carrying interfaces, not a constructed invertible transform.
**Classification:** A-Tierable-potential bridge; not a proof of PNT-DAI admission or OZDI.

## 1. What the current RR code actually says

The source defines:
- AHVRPNT moments a_j := A.ahvrpnt.moment j;
- RR coefficients r_n := I.rrCoeff n;
- a matrix T_(n,j) := I.matrix n j;
- lower triangularity: T_(n,j)=0 for j>n;
- coefficient identity: r_n=Σ_(j≤n)T_(n,j)a_j.

This is only a lower-triangular coefficient identity. It does NOT include:
- T_(n,n)≠0;
- finite-section invertibility;
- an explicit formula for T;
- compatibility of T across n;
- a norm bound on T or T⁻¹;
- identification of r with a canonical RR sequence from an independent construction.

In fact the current structure admits the degenerate assignment T=0 and r=0 for any AHVRPNT moment sequence. Thus lower triangularity plus the coefficient identity alone gives no injectivity and no legitimate inverse-transpose dual transport.

The scale-wise KGRHRRScaleHerglotz then asks for a positive measure on the unit circle whose moments are rho^n r_n. This is a separate existence field. It does not construct the measure from AHVRPNT or from the HVR [0,1] source.

## 2. What the HVR transport source adds

The HVR transport file gives a source measure on [0,1], a phase map to the unit circle, and a pushforward target measure. It still has an explicit transportedMomentIdentity field:
  ∫ z^n d(map phaseMap sourceMeasure)
    = rho^n r_n.

The phase map and exact identity are not derived from positivity. The interval-readout and native-HVR files similarly package the phase regularity and exact scaled RR readout as fields.

Therefore the existing chain is:
  AHVRPNT moments
    --(assumed lower-triangular coefficient identity)--> RR sequence
    --(assumed Herglotz moment measure / exact phase transport)--> bounded moments
    --> RR subexponentiality.

The final implication is proved in the source. The two central transports are still explicit admissions.

## 3. Correct finite inverse criterion

For a fixed N, let T_N=(T_(n,j))_(0≤n,j≤N). Since T_N is lower triangular:
  det(T_N)=∏_(n=0)^N T_(n,n).

Hence:
  [∀n≤N, T_(n,n)≠0] -> IsUnit(det T_N) -> Invertible(T_N).

This is the exact additional hypothesis needed for the finite inverse:
  a_[0,N]=T_N⁻¹r_[0,N].

For a finite P-dependent coefficient functional λ^T a, the dual transport is:
  λ^T a = (T_N⁻ᵀλ)^T r.

This finite identity is elementary once diagonal nonvanishing is supplied. No infinite inverse is needed for a fixed truncation.

For an N→∞ limit, finite invertibility is not enough. One also needs a weighted bound on T_N⁻ᵀλ_N and a tail estimate in the pairing with r.

## 4. A more economical alternative: avoid the inverse when possible

The PNT-DAI response is naturally a functional of the AHVRPNT moment sequence:
  D_P(s)=c_(P,s)+Σ_j λ_(P,s,j)a_j.

If the actual RR sequence is defined by r=T a, then instead of solving for a, seek a direct coefficient identity:
  λ_(P,s)=Tᵀη_(P,s)
on the finite truncation.

Then:
  λ^T a=η^T T a=η^T r.

This is the forward dual intertwiner. It avoids diagonal nonvanishing and matrix inversion entirely, provided one can solve the finite triangular system T_Nᵀη=λ. For arbitrary λ, this still requires nonzero diagonal; for the specific P-dependent λ it may be possible to construct η directly without a general inverse theorem.

Recommended order:
1. derive λ_(P,s,j) explicitly from the AHVRPNT Cayley germ;
2. derive the actual T_(n,j) from the RR construction;
3. attempt a direct finite η solution;
4. prove general diagonal nonvanishing only if the specific dual solve requires it.

## 5. Critical Cayley-radius obstruction

The AHVRPNT attachment defines:
  w(s)=(s-3/2)/(s+1/2),
and its moment expansion only on:
  |w|<1/3.

For real s>1, w(s) is real; for the PNT-DAI shifts s=2k+2a+3, it approaches 1 as k+a grows. It is not uniformly inside the original |w|<1/3 disk.

The attachment has a separate C_analytic field on the full unit disk, but this is precisely the analytic-extension obligation supplied downstream by HVR/RR growth. Therefore one cannot simply substitute the PNT-DAI shifts into the original Taylor series and claim a convergent coefficient functional λ·a.

A valid derivation must either:
- first establish full-disk analyticity and then justify the Taylor coefficient evaluation at w(s);
- use analytic continuation/overlapping disks with explicit coefficient bounds;
- or use the principal modulus-one CharacterWitness directly, avoiding the KGRH L≥2 attachment.

This radius issue is independent of the RR diagonal issue.

## 6. Parameter mismatch: principal PNT-DAI versus KGRH progression slice

The current AHVRPNTKGRHAttachmentSlice k L requires 2≤L and reconstructs the L-progression/KGRH logarithmic derivative with local-factor corrections. PNT-DAI's canonical moment data is the principal zeta/Mangoldt slice (modulus one).

A direct import is invalid. The bridge must use:
- a separately proved modulus-one principal RR construction; or
- an exact progression/character combination reconstructing the principal response, including all local factors; or
- the principal AHVR CharacterWitness and a new RR transform specifically for that response.

No parameter specialization is inferred.

## 7. P-functional pairing: what can actually be represented

For a finite P-gradient g and a selected test vector v:
  PFunctional(P,v)=gᵀv.

The PNT-DAI test vector is:
  v_s(k,m)=(-1)^m D.moment(m,s+2k+3).

The exact source identity is:
  PFunctional(P,v_s)=Σ_(k,m)g_(k,m)(-1)^mD.moment(m,s+2k+3).

A spectral representation would require an explicit operator S mapping this test vector to a function/polynomial on the RR circle, such that:
  PFunctional(P,v_s)
    =∫_T S_(P,s)(z)dν_rho(z) + correction.

The RR Herglotz moment identity can evaluate finite polynomials in z. It does not produce S_(P,s) by itself. The coefficient/germ map and its convergence must be supplied.

Also, the integral is a linear pairing. Positivity of ν_rho gives bounds and positive quadratic forms, but does not force this complex linear pairing to vanish.

## 8. Proposed minimal bridge packages

### RR-01 AHVR_RR_ACTUAL_TRIANGULAR_FORMULA
Derive the actual formula for T_(n,j) from the RR construction; identify its diagonal.

### RR-02 AHVR_RR_DIAGONAL_NONZERO
Prove T_(n,n)≠0 for all n, if the inverse method is used.

### RR-03 AHVR_RR_P_DEPENDENT_DUAL_SOLVE
For the specific PNT-DAI coefficient functional λ_(P,s), construct η_(P,s,N) with T_Nᵀη=λ, preferably directly.

### RR-04 AHVR_RR_HERGLOTZ_EXACT_TRANSPORT
Construct the circle measure/phase readout from the actual HVR source and prove the exact scaled moment identity; do not retain it as an arbitrary field.

### RR-05 AHVR_RR_PRINCIPAL_SLICE
Resolve the L=1 principal zeta parameter mismatch.

### RR-06 P_ADMISSION_RR_PAIRING
Prove the exact equality between the P-functional and the RR circle pairing, including completion/local-factor corrections and convergence.

### RR-07 RR_RELATION_ANNIHILATION
Supply an independent relation-persistence or analytical annihilation theorem. RR/Herglotz positivity alone cannot provide it.

## 9. Scope of the original audit

The recommendations below concern the progression interface. For the later conductor-one calculation see [the principal circle construction](AHVR_PRINCIPAL_CIRCLE_AND_FINITE_SHIFT_TRANSFER.md) and [the parent register](PNT_DAI_OZDI_CONDITIONAL_CLOSURE_B-TIER.txt#L5045) §62. The principal calculation leaves relation-sensitive vanishing open. [DAI index](README.md)

Do not start by proving a generic diagonal theorem for an unspecified matrix.

First locate the mathematical definition/construction of the RR coefficients and its intended triangular map. The current Lean AHVRPNTKGRHRRIntertwiner is only a structure with free matrix and rrCoeff fields; the code inspection did not locate a constructor deriving them from AHVRPNT moments.

If the RR map is an actual named construction elsewhere, import that exact definition. If it is not, the next task is to construct it from the AHVRPNT germ, including normalization and completion corrections, then derive its diagonal.

No compilation, worker submission, or evidence promotion is claimed.

---

[DAI overview](README.md) · [Unified register](PNT_DAI_OZDI_CONDITIONAL_CLOSURE_B-TIER.txt#L6375) · [P-admission and GP/HVR](PNT_DAI_P_ADMISSION_GP_HVR_MERGED_SPINE.md)
