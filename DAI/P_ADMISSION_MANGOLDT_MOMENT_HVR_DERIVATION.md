# P_ADMISSION_MANGOLDT_MOMENT_HVR_DERIVATION

**Parent:** P_ADMISSION_STRATEGIC_ANCHOR.
**Receiver:** PNT_DAI_OZDI_CONDITIONAL_CLOSURE.
**Status:** exact finite-coordinate identities and convergent scalar resolvent derived on paper; Lean adapter pending.
**Classification:** BX candidate for the algebraic identities after exact source-level type transport; the measure/resolvent derivation is conditional on the displayed convergence estimates. No analytic PNT-DAI admission is proved.

## 1. Exact source coordinate match

Secondgen uses:
  Secondgen.Admission.Index := ℕ×ℕ
  Secondgen.Admission.Poly := MvPolynomial Index ℚ
  zetaJet(i)=iteratedDeriv i.2 riemannZeta (2*(i.1:ℂ)+3)
  gradient(P,i)=evalP(pderiv i P)
  PFunctional(I,P,h)=Σ_(i∈I) gradient(P,i) h(i).

The OZDI receiver uses:
  CX01OZDI.Index := ℕ×ℕ
  CX01OZDI.Poly := MvPolynomial Index ℚ
  OZDI.jet(i)=iteratedDeriv i.2 riemannZeta (2*(i.1:ℂ)+3)
  CX01OZDI.gradient(P,i)=evalP(pderiv i P).

The two index and polynomial types are definitionally the same. The coordinate functions Secondgen.Admission.zetaJet and OZDI.jet are definitionally equal after unfolding. Consequently the two evaluation maps and evaluated gradients are definitionally equal after unfolding their definitions. This must be confirmed by a tiny native bridge module rather than by a broad import of all secondgen sources.

## 2. B-PNT-01: moment test is the P-functional

Let D be PrincipalAHVRMomentData and s∈ℂ. Define the moment-test vector (not yet an admissible FDSP deformation tangent):
  v_s^D(i)=(-1)^(i.2) D.moment(i.2, s+(2*i.1+3)).

The DAI adapter defines:
  pGradientMomentCombination(D,P,s)
    =Σ_(i∈P.vars) CX01OZDI.gradient(P,i)
       *(-1)^(i.2)*D.moment(i.2,s+(2*i.1+3)).

The exact bridge theorem is:
  pGradientMomentCombination(D,P,s)
    = Secondgen.Admission.PFunctional
        P.vars P v_s^D.

Proof: unfold pGradientMomentCombination, PFunctional, both gradient definitions, both evaluation maps, and both jet definitions. The finite sums then agree term-by-term.

No relation hypothesis is needed. The identity holds for every finite polynomial P and every s for which D.moment is defined.

Thus:
  PNT_DAI(D)
  ↔ ∀P, Relation(P) →
       ∀s, Re(s)>1 →
         PFunctional(P.vars,P,v_s^D)=0.

This is an exact identification of the DAI admission condition with the P_ADMISSION functional acting on a distinguished moment-test family.

## 3. B-PNT-02: canonical Mangoldt measure

For n≥1 let:
  t_n=n^(-2), x_n=log n,
  μ_Λ=Σ_(n≥1) Λ(n)n^(-3) δ_(t_n,x_n).

This is a positive atomic measure because Λ(n)≥0. It is finite:
  Σ_(n≥1) Λ(n)n^(-3) < ∞,
by ordinary von-Mangoldt Dirichlet-series convergence at exponent 3.

For each fixed m≥0:
  ∫ |x|^m dμ_Λ
    =Σ_(n≥1) Λ(n)n^(-3)(log n)^m <∞.
This follows from logarithmic multiplication of an absolutely convergent von-Mangoldt Dirichlet series, or the standard bound (log n)^m≪_(m,ε)n^ε with ε<2.

The canonical moment data satisfies, for Re(w)>1:
  D.moment(m,w)
    =Σ_(n≥1) Λ(n)(log n)^m n^(-w).

Hence:
  (-1)^m D.moment(m,s+2k+3)
    =∫ t^(k+s/2)(-x)^m dμ_Λ.

For a finite polynomial support I and g_i=gradient(P,i), put:
  G_P(t,x)=Σ_(k,m)∈I g_(k,m)t^k(-x)^m.

Then:
  pGradientMomentCombination(D,P,s)
    =∫ t^(s/2)G_P(t,x)dμ_Λ.

All sums over (k,m) are finite. The integral is absolutely convergent for Re(s)>1 by the finite logarithmic moments above.

**Measure distinction:** μ_Λ is not the canonical P_ADMISSION GP measure
  μ_GP=Σ n^(-3)δ_(n^(-2),log n),
and is not an S02 code-dependent measure μ_(c,q). In particular Λ(n) vanishes away from prime powers and at n=1, so no pointwise domination/equality with μ_GP is available.

## 4. Scalar HVR / Stieltjes transform

Define the scalar P-gradient Stieltjes transform:
  R_(P,Λ)(w)
    =∫ [t/(1-wt)] G_P(t,x)dμ_Λ(t,x), |w|<1.

Since t∈(0,1], the geometric expansion
  t/(1-wt)=Σ_(r≥1) w^(r-1)t^r
converges uniformly in t∈[0,1] on each compact disk |w|≤ρ<1. The measure integral of |G_P| is finite by Section 3. Therefore termwise integration is justified and:
  R_(P,Λ)(w)
    =Σ_(r≥1)w^(r-1)∫t^rG_P(t,x)dμ_Λ.

But:
  ∫t^rG_P(t,x)dμ_Λ
    =Σ_(n≥1)Λ(n)b_P(n-1)n^(-2r)
    =pGradientVonMangoldtTransform(P,2r)
    =M_P(2r).

Consequently:
  R_(P,Λ)(w)=Σ_(r≥1)w^(r-1)M_P(2r).

If PNT_DAI(D) holds for a relation P, then M_P(s)=0 for every Re(s)>1, hence every coefficient M_P(2r) vanishes and:
  R_(P,Λ)(w)=0 for |w|<1.

This is a scalar Stieltjes transform of a generally complex finite measure (the density G_P against μ_Λ), encoding the even positive-integer samples of the Mangoldt Mellin transform. It is not automatically a Herglotz function: G_P need not be nonnegative or real-valued. It is not the S03 matrix HVR resolvent and is not the external AHVR zero-counting resolvent until an explicit measure/intertwiner theorem identifies them.

## 5. Common coefficient sequence and the DAI PFA poles

The DAI coefficient is:
  b_P(n-1)
    =Σ_(k,m)g_(k,m)(-log n)^m n^(-(2k+3)).

The Mangoldt Dirichlet coefficient is:
  pGradientDirichletCoeff(P,n)=Λ(n)b_P(n-1).

The separate DAI PFA resolvent is:
  H_P(z)=Σ_(n≥1)b_P(n-1)/(1-z/n²).

At z=n²:
  Res_(z=n²)H_P(z)=-n²b_P(n-1).

If M_P(s)=0 on Re(s)>1, exact Dirichlet-series uniqueness gives:
  Λ(n)b_P(n-1)=0 for all n≥1.

At a prime p, Λ(p)=log p≠0, so:
  b_P(p-1)=0,
and:
  Res_(z=p²)H_P(z)=0.

This identifies the prime-index part of the DAI PFA pole data with the PNT-DAI coefficient receiver.

Do not claim all square-pole residues vanish: Λ(n)=0 when n is not a prime power, and the Mangoldt transform does not directly recover b_P(n-1) there.

## 6. Strict non-identification with frozen S05/S03

Three resolvents must remain distinct:

1. R_(P,Λ)(w): newly defined scalar Stieltjes transform of the Mangoldt-weighted measure μ_Λ, support parameter t∈(0,1].
2. H_P(z): DAI all-natural PFA coefficient resolvent, with poles at z=n².
3. S03/S05 FDSP₂ package resolvents: code-dependent matrix HVR on [0,1] and the auxiliary coefficient resolvents on their declared coefficient rows.

The common arithmetic data are the finite gradient g and, for the DAI PFA/Mangoldt pair, the coefficient sequence b_P. An explicit coefficient/measure intertwiner is required before identifying R_(P,Λ) with S03 HVR or H_P with the frozen S05 auxiliary resolvent.

## 7. Lean adapter plan

The first bridge can be implemented in a narrowly scoped module importing only:
- FDSN_OZDI_TRANSFER.PreLean.Framework.AHVRMomentAdapter;
- FDSN_OZDI_TRANSFER.PreLean.DAI.PNTDAIConditionalClosure;
- PreLean.Spine.Admission.PFunctional.

Potential source location:
  secondgen/PreLean/Spine/Admission/PNTDAIMomentTangent.lean

The module should expose:
- mangoldtMomentTangent;
- pGradientMomentCombination_eq_PFunctional;
- mangoldtMeasure_moment;
- mangoldtHVR_powerSeries;
- PNT_DAI_iff_PFunctional_annihilates_moment_tangent;
- mangoldtCoefficient_eq_PFA_prime_residue (after the exact DAI coefficient/residue definitions are imported).

Do not add this module to a default target. The two Lake packages currently have different source roots and pinned dependency configurations (Secondgen and BKQRH_OZI). Before registering a cross-package import, resolve that package boundary explicitly; do not duplicate definitions or silently mix toolchain caches.

## 8. Evidence boundary

Derived on paper:
- exact finite P-functional/moment-tangent identity;
- Mangoldt atomic measure moment identity;
- scalar Stieltjes expansion and coefficient identification;
- prime coefficient and DAI PFA residue connection.

Not yet done:
- native Lean bridge module;
- source-level package integration across the two Lake packages;
- identification with external AHVRPrimeMoments;
- identification with S03/S05 resolvents;
- proof of CX_PNT -> PNT_DAI;
- proof of unconditional OZDI.

No native compilation, worker request, or evidence promotion is claimed.


## 9. The actual analytical obstruction: relation persistence is not automatic

The identity
  PNT_DAI(D) iff PFunctional(P,v_s^D)=0 for every Re(s)>1
is an exact reformulation of the admission condition. It is not a consequence of P(Z)=0 alone.

The chain rule only gives:
  d/dε P(Z+εv)|_(ε=0)=PFunctional(P,v).
A relation P(Z)=0 at ε=0 does not imply P(Z+εv)=0 for ε near zero, and therefore does not imply that this derivative vanishes.

Accordingly, v_s^D must not be silently called an admissible FDSP tangent. It is presently a distinguished family of test directions. To identify it with the tangent in PAdmissionNode, one must construct an actual admissible deformation Z(ε) with Z'(0)=v_s^D, or prove a separate relation-persistence/annihilation theorem.

The remaining analytical bridge must therefore supply a new mechanism:
  selected CX_PNT / RH / AHVR hypotheses
    + the numerical relation P(Z)=0
    -> PFunctional(P,v_s^D)=0 for all Re(s)>1.

This is the exact relation-sensitive theorem. Ordinary PNT asymptotics, the definition of the Mangoldt measure, and positivity of a GP Gram do not establish it.

A useful diagnostic is to separate two claims:
(A) geometric realization: v_s^D is an admissible tangent of the P_ADMISSION deformation;
(B) analytic annihilation: the relation P(Z)=0 forces the P-functional to vanish on v_s^D.
Either would be sufficient to supply the relevant vanishing only with its additional persistence or stationarity hypotheses. Neither is currently established.

---

[DAI overview](README.md) · [Unified register](PNT_DAI_OZDI_CONDITIONAL_CLOSURE_B-TIER.txt#L6375) · [P-admission and GP/HVR](PNT_DAI_P_ADMISSION_GP_HVR_MERGED_SPINE.md)
