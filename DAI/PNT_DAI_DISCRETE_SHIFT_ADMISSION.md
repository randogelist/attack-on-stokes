# PNT_DAI_DISCRETE_SHIFT_ADMISSION

**Parent:** P_ADMISSION / PNT-DAI conditional OZDI receiver.
**Source donor:** secondgen/P_NATIVE_IDENTIFIED_B-TIER.txt, Sections 46–49.
**Target:** replace the continuum of PNT-DAI moment tests by a discrete integer shift family.
**Status:** exact on-paper equivalence for finite polynomial support, conditional only on the already-derived arithmetic shift-orbit totality lemma. Lean adapter pending.
**Classification:** BX candidate after source theorem reconciliation; this is a reformulation of the same admission strength, not a weaker conjecture.

## 1. Definitions

Let
  Z_(k,m)=ζ^(m)(2k+3),
  g_(k,m)=(∂_(k,m)P)(Z),
for a polynomial P with finite coordinate support I⊂ℕ×ℕ.

Define the arithmetic shift vector:
  S^a Z(k,m)=ζ^(m)(2k+2a+3), a∈ℕ.

Define the finite P-functional shift response:
  D_P(a)=Σ_(k,m)∈I g_(k,m) ζ^(m)(2k+2a+3).

The ordinary PFA shift vector is S^a Z. Its response is:
  D_P^PFA(a)=sum_(k,m in I) g_(k,m) zeta^(m)(2k+2a+3)
            =PFunctional(P.vars,P,S^a Z).

Separately, the Mangoldt PNT-DAI test vector is:
  v_(2a)^D(k,m)=(-1)^mD.moment(m,2a+2k+3),
where D.moment(m,w)=sum_n Lambda(n)(log n)^m n^(-w).
It is not equal to S^a Z in general. The two test families share the
same P-gradient but differ by the von-Mangoldt weight in their arithmetic
Dirichlet representations.

## 2. Tail shift-orbit totality

For every finite set I of distinct pairs (k_i,m_i), the family
  {S^a Z|_I : a≥A}
spans ℂ^I for every fixed A∈ℕ.

Proof: suppose c_i∈ℂ satisfy
  Σ_i c_i ζ^(m_i)(2k_i+2a+3)=0
for every integer a≥A.

Expand the absolutely convergent Dirichlet series:
  Σ_(n≥1) C_n n^(-2a)=0,
where
  C_n=Σ_i c_i(-log n)^(m_i)n^(-(2k_i+3)).

Because I is finite,
  Σ_n |C_n| n^(-2A) <∞
(after increasing A to at least 1; each C_n=O((log n)^M n^(-3))).

We recover C_N successively. Suppose C_1,...,C_(N-1)=0. Multiply the identity by N^(2a):
  C_N + Σ_(n>N) C_n(N/n)^(2a)=0.

For a≥A≥1, the tail is dominated by
  Σ_(n>N)|C_n|(N/n)^(2A)<∞.
Each summand tends to zero as a→∞. Dominated convergence gives C_N=0.

Thus C_n=0 for all n≥1:
  Σ_i c_i(-log n)^(m_i)n^(-(2k_i+3))=0.

The finite exponential-polynomial separation lemma (the existing Section 5 donor) forces every c_i=0. The annihilator of the shift tail is therefore zero, proving totality.

In particular, omission of the a=0 shift causes no loss: the tail a≥1 is already total.

## 3. Discrete admission implies zero gradient

If:
  D_P(a)=0 for every a≥1,
then the evaluated gradient g=(g_i) annihilates the total family {S^a Z:a≥1}. Tail totality gives:
  g_i=0 for every i∈I.

Conversely, if g=0, then D_P(a)=0 for every a≥0, and the complex ordinary shift transform also vanishes:
  Σ_i g_i ζ^(m_i)(s+2k_i+3)=0
for every s in its domain.

The ordinary PFA shift-tail condition:
  D_P^PFA(a)=0 for every integer a≥1
is equivalent, by tail shift totality, to ∇P(Z)=0.

Separately, the PNT-DAI moment condition:
  pGradientMomentCombination(D,P,s)=0 for every Re(s)>1
also forces ∇P(Z)=0 through the Mangoldt Dirichlet coefficient identity,
Dirichlet uniqueness and the finite prime-row receiver. Conversely,
∇P(Z)=0 makes both response families vanish.

Thus the two universal admission conditions are equivalent after
the common finite-gradient receiver, but their individual test vectors
and analytic providers are not identical. In particular, do not use
(-1)^mD.moment(m,w)=ζ^(m)(w): the left side is a von-Mangoldt
logarithmic moment.

## 4. Generating-function formulation

Define the arithmetic shift generating function:
  H_P(z)=Σ_(a≥0)D_P(a)z^a, |z|<1.

It has the Dirichlet-resolvent representation:
  H_P(z)
    =Σ_(n≥1)b_P(n-1)/(1-z/n²),
where
  b_P(n-1)=Σ_(k,m)g_(k,m)(-log n)^m n^(-(2k+3)).

The discrete condition D_P(a)=0 for every a≥1 is equivalent to:
  H_P(z)=D_P(0) on |z|<1.

Coefficient comparison alone leaves D_P(0) undetermined. The totality argument below supplies its vanishing even for a nonhomogeneous polynomial.

Nevertheless, tail shift totality proves that a constant shift generating function already forces g=0: all coefficients with a≥1 vanish, and the shift tail separates the finite gradient.

If P is homogeneous of positive degree d and P(Z)=0, Euler's identity gives:
  D_P(0)=∇P(Z)·Z=dP(Z)=0.
In that special case the discrete admission gives H_P≡0.

For nonhomogeneous P, do not infer D_P(0)=0 from P(Z)=0; the constant term P_0 and homogeneous-degree cancellation must be handled separately. The direct finite-gradient totality argument avoids needing to split homogeneous components.

## 5. Relation to the AHVR bridge

The discrete shift values have the completed-zeta/AHVR representation:
  ζ^(m)(2k+2a+3)
    = LeibnizJet_m[g(s)ξ(s)] at s=2k+2a+3,
where
  g(s)=2π^(s/2)/(s(s-1)Γ(s/2)).

The ordinary D_P(a) uses ξ(s), the Bell recurrence on the logarithmic jets, and the inverse completion factor. The signed Mangoldt response M_P(2a) is linear in the logarithmic jets and the explicit corrections.

This suggests a sharper target than uniform annihilation over all complex s:
  PNT_DAI_AHVR_DISCRETE_SHIFT_TRANSFER:
    P(Z)=0 and selected RH/AHVR inputs
      -> D_P(a)=0 for every integer a≥1.

Because the discrete shifts are already total on every finite support, this suffices to force ∇P(Z)=0 and hence OZDI by the existing minimal-relation receiver.

However, this does not remove the relation-sensitive analytical difficulty. The implication from P(Z)=0 to all discrete shift responses vanishing is itself equivalent to the full PNT-DAI admission for the canonical moment data. It is a better-shaped target, not a weaker assumption.

## 6. Consequence for the merged spine

The recommended analytical endpoint is now:

  P_ADMISSION
    -> finite evaluated gradient g
    -> discrete AHVR shift tests D_P(a), a≥1
    -> tail shift-orbit totality
    -> g=0
    -> minimal-degree relation contradiction
    -> OZDI.

The continuous Mangoldt Mellin transform remains useful as a spectral representation and as an analytic route to the discrete tests. It is no longer necessary to make uniform-in-s every intermediate proof obligation if the discrete transfer can be established directly.

Keep separate:
- the algebraic totality theorem (derived on paper);
- the relation-sensitive AHVR-to-discrete-annihilation theorem (open);
- the historical generic PNT-DAI conditional receiver (native pass at its exact old source revision);
- the newer Joint* Lean route (source-present, native status UNKNOWN).

## 7. Exact next proof obligation

Prove or derive:
  Relation(P) ∧ selected RH/AHVR hypotheses
    -> ∀a≥1, D_P(a)=0.

A useful finite-block form is:
  for I=support(P), choose a_1,...,a_d≥1 such that
    A_I[j,i]=ζ^(m_i)(2k_i+2a_j+3)
is invertible.
Then:
  A_I g=0 -> g=0.

The shift indices may depend on the finite support I. No uniform fixed list of shifts for all polynomial supports is claimed.

No Lean compilation, worker submission, or evidence promotion is claimed.


## 8. Finite support-dependent detector — only finitely many AHVR shifts are needed

Let d=|I|. Tail totality says:
  span_C{S^a Z|_I:a≥1}=C^I.

By finite-dimensional linear algebra, there exist d indices
  1≤a_1<...<a_d
such that the d×d matrix
  A_I[j,i]=ζ^(m_i)(2k_i+2a_j+3)
is invertible.

For the relation gradient vector g:
  (D_P(a_j))_(j=1)^d=A_I g.

Therefore the finite system
  D_P(a_j)=0, j=1,...,d
already implies g=0.

This is a useful proof-engineering refinement:
- the receiver does not need every positive shift;
- it does not need a uniform shift bound over all polynomial supports;
- for each fixed relation P, it needs only d real AHVR evaluations;
- the selected shifts may depend on the finite support I.

The AHVR provider target can therefore be stated supportwise:
  for each finite I, choose an invertible shift block A_I;
  for every relation P supported on I, prove the d selected AHVR
  responses D_P(a_j) vanish.

The determinant/nonvanishing is unconditional on paper by shift-tail totality. The relation-sensitive vanishing at those selected shifts remains open and equivalent to the full admission after the detector is applied.

For general I the argument above supplies an unspecified subset of size |I|. A stronger explicit construction is now available in [Principal circle measure and finite shift transfer](AHVR_PRINCIPAL_CIRCLE_AND_FINITE_SHIFT_TRANSFER.md), §1. After filling lower derivative orders by zero coefficients, the first Σ_k(1+M_k) positive shifts work for both channels. When all lower orders already occur, this number is |I|.


================================================================================
## 9. CORRECTION — DISCRETE ZETA SHIFTS ARE NOT MANGOLDT MOMENTS
================================================================================

The earlier wording in Sections 1, 3 and 5 that identifies
  (-1)^m D.moment(m,w) = zeta^(m)(w)
for PrincipalAHVRMomentData is incorrect for the actual adapter.

The source definition in
  FDSN_OZDI_TRANSFER/PreLean/Framework/AHVRMomentAdapter.lean
is:
  D.moment(m,w)
    = sum_n Lambda(n)(log n)^m n^(-w).

Thus D.moment is a logarithmic derivative / von-Mangoldt moment,
not an ordinary zeta-derivative moment. In particular:
  (-1)^m D.moment(m,w)
is not generally zeta^(m)(w).

The two channels must be kept separate:

(A) Ordinary PFA shift channel:
  S^a Z(k,m)=zeta^(m)(2k+2a+3),
  D_P^PFA(a)=sum_(k,m) gradient_(k,m)(P) S^a Z(k,m).
This is the coefficient sequence of the ordinary PFA generating
function H_P(z)=sum_n b_P(n-1)/(1-z/n^2).

(B) Mangoldt PNT-DAI channel:
  M_P(s)=sum_n Lambda(n)b_P(n-1)n^(-s),
which is exactly pGradientMomentCombination(D,P,s) after the
principal moment reconstruction.

They share the same finite evaluated gradient and coefficient
b_P, but differ by the Lambda(n) weight. Neither response family
may be substituted for the other without a separately proved
arithmetic transform.

The completed-zeta/AHVR representation of ordinary zeta derivatives
uses the principal xi zero-resolvent together with explicit
archimedean factors. It is not the same as the prime-power moment
series alone.

Accordingly the discrete shift receiver is a PFA-side finite
support detector. It can force the gradient to vanish once its
ordinary zeta-shift responses vanish. The PNT-DAI moment receiver
remains a separate provider route.

New source attachment:
  Irrationality-operator/FDSN_OZDI_TRANSFER/PreLean/DAI/
    AHVRFiniteShiftBlockReceiver.lean

It defines pfaShiftJet, pfaShiftResponse, pfaShiftBlockResponse,
and the support-specific PFAFiniteShiftDetector interface. The
finite detector theorem is conditional on the explicit separation
field, whose arithmetic provider is the on-paper shift-tail totality
argument. It does not derive relation-sensitive shift-response
vanishing.

Source registration:
  PNTDAIOZDIFutureEndpoints (opt-in only; default targets unchanged).

No Lean/Lake/kernel execution, worker submission, or evidence
promotion is claimed.
Remaining WX endpoints: 3

---

[DAI overview](README.md) · [Unified register](PNT_DAI_OZDI_CONDITIONAL_CLOSURE_B-TIER.txt#L6375) · [P-admission and GP/HVR](PNT_DAI_P_ADMISSION_GP_HVR_MERGED_SPINE.md)
