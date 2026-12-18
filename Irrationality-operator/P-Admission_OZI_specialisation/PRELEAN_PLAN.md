# PreLean plan — P-Admission_OZI_specialisation

Status: documentation only; no Lean source prepared or compiled.

## 1. Formal target

Define a finite-index value family
[
Z(k)=\operatorname{riemannZeta}(2k+3)
]
with the real/complex coercions made explicit in the actual Mathlib API.

Target declaration (proposed name):
`oddZetaValues_algebraicallyIndependent_of_polynomialKGRH`.

Its theorem type must expose the strong polynomial KGRH condition as an explicit proposition-valued argument. Do not install it as a global axiom.

## 2. Proposed module spine

```text
P-Admission_OZI_specialisation/
  README.md
  SPINE.md
  CX_POLYNOMIAL_KGRH.md
  P_ADMISSION_SPECIALISATION.md
  P-Admission_OZI_specialisation_B-TIER.txt
  PRELEAN_PLAN.md
  PreLean/
    main.lean                         (not yet created)
    Spine/
      AperyMomentState.lean           (candidate)
      PolynomialObservable.lean       (candidate)
      KingsPrimeProduct.lean          (candidate)
      StrongToWeakAdmission.lean      (candidate)
      PNT_RationalPhaseCollapse.lean  (candidate)
      AlgebraicIndependence.lean      (candidate)
    AdmissionCheck.lean               (candidate)
```

These are proposed module names, not existing declarations or verified imports. Do not create placeholder theorem declarations with `sorry`.

## 3. Reuse order

1. Reuse the exact Mathlib Riemann-zeta definitions and established fixed-modulus PNT-in-AP theorem available at the adopted toolchain.
2. Reuse the existing Apéry/HVR/GP source only after exact declaration and dependency inspection.
3. Reuse the existing KINGS product machinery only if its phase, progression and continuation definitions match this value-only specialization.
4. Keep the existing derivative-index OZDI P-functional imports separate until an exact adapter is proved.

## 4. Formal obligations

- Define the finite polynomial index type and evaluation map without duplicating an existing compatible project type.
- Define (D_{F,L}(s)) on (\Re s>1) and prove absolute/local uniform convergence there.
- Define strong continuation as an explicit structure/proposition carrying a holomorphic continuation and a nonvanishing proof on (\Re s>1/2), together with agreement with the initial function.
- Derive holomorphy of the logarithmic derivative near (s=1).
- Prove the strong-to-weak Abelian limit.
- Prove the rational phase-collapse lemma for (q\mid L).
- Apply fixed-(L) PNT-AP and its Abelian partial-summation corollary.
- Derive the contradiction (0=1).
- Package the result for all finite (r) and all nonconstant rational polynomials.
- Audit the explicit CX assumptions at the capstone.

## 5. Critical formalization safeguards

- The phase is (e^{2\pi i\alpha_F(p-1)}); do not silently substitute the older higher-degree KINGS phase (p^{3k-1}(p-1)).
- The modulus is selected after (F) and (J) are fixed; no uniform-in-(F) or common-subsequence assertion is available.
- PNT-AP is used at one fixed selected modulus. No uniform PNT estimate as (L\to\infty) is needed.
- The weak criterion alone proves the forward algebraic-independence implication; the converse/equivalence additionally uses prime equidistribution for irrational linear phases.
- The derivative-index OZDI functional is not the same as the value-only KINGS admission series.
- No theorem should conclude the strong CX from classical RH or from positivity of the Apéry Gram matrix without a new proved analytic bridge.

## 6. Execution boundary

PreLean preparation is not compiler authorization. No local Lean/Lake execution or kernel audit is allowed. A future native work request requires separate explicit user authorization of the exact source revision, package, target and native E worker under the adopted workflow.
