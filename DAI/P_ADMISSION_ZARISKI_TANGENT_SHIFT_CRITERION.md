# P_ADMISSION_ZARISKI_TANGENT_SHIFT_CRITERION

**Parent:** P_ADMISSION strategic identity.
**Receivers:** PNT_DAI_DISCRETE_SHIFT_ADMISSION and CX_PNT_DAI → OZDI.
**Status:** exact algebraic-geometric reformulation on paper, conditional on the arithmetic shift-tail totality theorem.
**Signal:** !! substantial structural identification.
**Classification:** BX candidate after a small native algebraic bridge; not a new proof of OZDI.

## 1. Arithmetic coordinate algebra

Let
  R=ℚ[X_i : i∈Index], Index=ℕ×ℕ,
and define evaluation
  ev_Z : R → ℂ,
  ev_Z(X_(k,m))=Z_(k,m)=ζ^(m)(2k+3).

The arithmetic relation ideal is
  I_Z=ker(ev_Z).

The coordinate algebra is
  A_Z=R/I_Z ≅ ℚ[Z_(k,m) : (k,m)∈Index].

A polynomial P is an arithmetic relation precisely when P∈I_Z.

## 2. Zariski tangent space at the arithmetic point

A direction v:Index→ℂ defines the directional derivative
  δ_v(P)=Σ_(i∈supp(P)) (∂_iP)(Z) v_i.

The Zariski tangent space of the relation scheme at the evaluation point is
  T_Z(I_Z)
   ={v∈ℂ^Index : δ_v(P)=0 for every P∈I_Z}.

Equivalently, it is the space of ℚ-derivations
  Der_ℚ(A_Z,ℂ)
with the A_Z-module structure on ℂ induced by evaluation.

This equivalence is the standard universal property of Kähler differentials:
  Der_ℚ(A_Z,ℂ) ≅ Hom_ℂ(Ω_(A_Z/ℚ)⊗_(A_Z)ℂ, ℂ).

Thus a P_ADMISSION tangent is mathematically meaningful as an algebraic tangent precisely when it annihilates every relation gradient.

## 3. Ordinary shifts and the Zariski tangent space

For a≥1 define
  v_a(k,m)=ζ^(m)(2k+2a+3).

The ordinary PFA response is
  D_P(a)=δ_(v_a)(P)
        =Σ_(k,m) (∂_(k,m)P)(Z) ζ^(m)(2k+2a+3).

Therefore:
  ordinary positive-shift annihilation
    iff v_a∈T_Z(I_Z) for every a≥1.

In words: every positive arithmetic shift vector is required to be a tangent direction to the full algebraic relation scheme at Z.

CORRECTION: The actual signed Mangoldt vector at s=2a contains derivatives of −ζ′/ζ. The two block vanishing conditions are equivalent by [Principal circle measure and finite shift transfer](AHVR_PRINCIPAL_CIRCLE_AND_FINITE_SHIFT_TRANSFER.md), §1. The equality P(Z)=0 alone supplies neither condition.

## 4. Tail totality forces the full tangent space

For every finite coordinate set I, the arithmetic shift-tail theorem gives:
  span_ℂ{v_a|_I : a≥1}=ℂ^I.

Now suppose every v_a lies in T_Z(I_Z). For any relation P supported on I, its evaluated gradient g_P is a linear functional on ℂ^I and:
  g_P(v_a|_I)=D_P(a)=0 for every a≥1.

Since the restricted shift vectors span ℂ^I:
  g_P=0.

Hence every arithmetic relation has zero evaluated gradient.

## 5. Zero evaluated gradients force the relation ideal to vanish

Assume I_Z contains a nonzero polynomial. Choose a nonzero relation P of minimal total degree.

Since ev_Z(P)=0, P cannot be a nonzero constant. Over characteristic zero, at least one formal partial derivative ∂_iP is a nonzero polynomial of strictly smaller total degree.

But the previous section gives:
  ev_Z(∂_iP)=∂_iP(Z)=0.

Thus ∂_iP is a nonzero arithmetic relation of smaller total degree, contradicting minimality.

Therefore:
  I_Z={0}.

Equivalently, the entire coordinate family
  {ζ^(m)(2k+3): k≥0,m≥0}
is algebraically independent over ℚ.

Conversely, if I_Z=0, then T_Z(I_Z)=ℂ^Index and every shift vector belongs to it. Thus the equivalence is exact.

## 6. Main equivalence

Combining Sections 3–5:
  [∀a≥1, ∀P∈I_Z, D_P(a)=0]
    ↔ [T_Z(I_Z)=ℂ^Index]
    ↔ [I_Z=0]
    ↔ [OZDI].

The first condition is equivalent to discrete PNT-DAI for canonical moment data by finite separation in both channels. Therefore the source-level equivalence CX_PNT_DAI ↔ OZDI has a transparent algebraic-geometric explanation: the shift vectors form a finite-support-total family of proposed tangent directions, and their annihilation forces the arithmetic relation scheme to have zero ideal.

This does not prove either side. It identifies the exact geometry of the conditional assumption.

## 7. P_ADMISSION architecture consequence

The P_ADMISSION node should distinguish two tangent concepts:

A. **Ambient admissible tangent:** a direction allowed by the analytic/FDSP deformation space and represented by the GP/HVR Gram.

B. **Arithmetic Zariski tangent:** a direction v satisfying δ_v(P)=0 for every exact polynomial relation P(Z)=0.

The PNT-DAI shift vectors v_a are proposed arithmetic Zariski tangent directions. The missing bridge is to show they are actually supplied by the analytic admissible tangent geometry, or to prove their relation-annihilation directly by an independent AHVR theorem.

The existing PAdmissionNode does not yet establish this: it stores a tangent, Gram positivity and a Riesz representation as witness fields, but does not prove that the tangent equals v_a or annihilates every relation.

The finite GP/HVR Riesz compatibility bridge from P_ADMISSION_GP_HVR_COMPATIBILITY is therefore a metric representation layer. The Zariski tangent criterion is the algebraic relation layer. They meet only after a theorem identifies the actual admissible tangent directions with the shift vectors and proves the required relation persistence.

## 8. Lean formalization plan

This criterion can be formalized without importing AHVR or GP:

1. Define arithShiftDirection a : Index → ℂ.
2. Prove pFunctional_eq_shiftDirectionalDerivative.
3. Define ArithmeticZariskiTangent v := ∀ P, Relation P → PFunctional ... v = 0.
4. Prove ordinaryShiftAnnihilation_iff_shiftDirections_tangent.
5. Import the finite-support shift-tail totality theorem.
6. Prove all shift directions tangent implies every finite relation has zero evaluated gradient.
7. Use minimal total degree to prove relationIdeal = ⊥.
8. Conversely, relation ideal zero makes the tangent condition vacuous.

This should be a small standalone algebraic bridge in the PNT-DAI package. The AHVR provider then only has to establish the shift-direction tangent membership.

## 9. Evidence boundary

Derived on paper:
- exact Zariski tangent / derivation interpretation;
- ordinary shift annihilation as shift-vector tangent membership;
- shift-tail totality implies every relation gradient vanishes;
- minimal-degree descent implies OZDI;
- converse from OZDI.

Conditional:
- arithmetic shift-tail totality, whose source derivation is recorded in secondgen/P_NATIVE_IDENTIFIED_B-TIER.txt §46.

Not established:
- any proof that P(Z)=0 forces the shift vectors to lie in the Zariski tangent space;
- realization of the shifts as admissible FDSP tangents;
- RH/AHVR derivation of the tangent-membership condition;
- Lean/native verification of this bridge.

This is a structural equivalence, not an unconditional odd-zeta independence proof.

---

[DAI overview](README.md) · [Unified register](PNT_DAI_OZDI_CONDITIONAL_CLOSURE_B-TIER.txt#L6375) · [P-admission and GP/HVR](PNT_DAI_P_ADMISSION_GP_HVR_MERGED_SPINE.md)
