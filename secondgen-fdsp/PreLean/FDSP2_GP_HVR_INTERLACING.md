# FDSP2_GP_HVR_INTERLACING

**Parent:** FDSP2_GP_HVR_GRAM_PENCIL
**Mode:** PreLean / B-Tier derivation
**Status:** complete on paper for finite nested blocks; Lean formalization pending.
**Scope:** fixed truncation N and nested finite coordinate blocks I ⊂ J.

## 1. Setup

Let I ⊂ J ⊂ ℕ₀×ℕ₀ be finite sets with
  d=|I|,  n=|J|=d+q.

Fix N large enough that the GP and HVR Gram matrices on J are
positive definite. It is enough to take N≥N₀(J) from the
prime-witness coercivity result.

Write
  G_J=K^{GP}_{J,N}, H_J=K^{HVR}_{J,N},
  G_I=K^{GP}_{I,N}, H_I=K^{HVR}_{I,N}.

Because I⊂J and the entries are defined by the same feature sums,
G_I and H_I are exactly the principal restrictions of G_J and H_J
to the coordinate subspace indexed by I. They are positive definite.

## 2. Generalized Rayleigh quotient

For nonzero x∈ℝ^J, define
  R_J(x)=xᵀH_Jx/(xᵀG_Jx).

For x∈ℝ^I, the same quotient is obtained by extending x by zero
on J\\I. Thus R_I is the restriction of R_J to the coordinate
subspace E_I⊂ℝ^J.

Let the generalized eigenvalues, in nondecreasing order and with
algebraic multiplicity, be
  β₁≤...≤β_n   for (H_J,G_J),
  α₁≤...≤α_d   for (H_I,G_I).

Since G_J and H_J are real symmetric positive definite, the
generalized Courant–Fischer min-max principle applies.

## 3. Cauchy interlacing theorem for the Gram pair

The min-max formula gives
  β_j = min_{dim S=j} max_{x∈S\\{0}} R_J(x).

Restricting the minimizing family to subspaces S⊂E_I gives
  β_j ≤ α_j,  1≤j≤d.

The max-min formula gives
  α_j = max_{S⊂E_I, dim S=d-j+1}
             min_{x∈S\\{0}} R_J(x).

The corresponding unrestricted maximum in ℝ^J is
  β_{j+q} = max_{dim S=n-(j+q)+1}
                 min_{x∈S\\{0}} R_J(x).

Since n=d+q, both subspace dimensions equal d-j+1.
The restricted family is contained in the unrestricted family, hence
  α_j ≤ β_{j+q}.

Therefore
  β_j ≤ α_j ≤ β_{j+q},  1≤j≤d.

For a one-coordinate extension (q=1):
  β_j ≤ α_j ≤ β_{j+1}.

This is generalized Cauchy interlacing for a nested pair of
positive-definite Gram matrices. It does not require G_J and H_J
to commute, nor does it require the normalized matrix
G_J^(-1/2)H_JG_J^(-1/2) to have I as a coordinate principal block.

## 4. Spectral counting-function bound

Define the unnormalized counting functions
  C_I(x)=#{j≤d : α_j≤x},
  C_J(x)=#{j≤n : β_j≤x}.

Interlacing implies
  0 ≤ C_J(x)-C_I(x) ≤ q
for every real x.

For the empirical spectral distribution functions
  F_I(x)=C_I(x)/d,
  F_J(x)=C_J(x)/n,
one obtains
  |F_I(x)-F_J(x)| ≤ q/n.

Thus if q=o(n), the empirical distribution functions of the
nested blocks differ uniformly by o(1).

In particular, for a one-coordinate extension the discrepancy
is at most 1/(d+1).

## 5. What this does and does not imply

The interlacing result is exact for every fixed N≥N₀(J).

It gives:
- monotone bracketing of ordered eigenvalues under nested coordinate
  restriction;
- a rank/codimension bound on spectral counting functions;
- asymptotic insensitivity of empirical distributions to adding
  o(|J|) coordinates, provided the compared blocks are nested.

It does not by itself prove:
- convergence of the empirical spectral distributions;
- tightness of the family as |I|→∞;
- uniform positive lower or upper eigenvalue bounds independent of I;
- a limiting operator on the full infinite coordinate space.

The prime-witness coercivity constants depend on the block I.
They cannot be used as uniform-in-dimension bounds without a new estimate.

## 6. Next analytical obligations

1. Choose and freeze a canonical exhaustion I₁⊂I₂⊂... of ℕ₀².
2. Seek block-uniform trace or operator-norm estimates for G_{I_d,N}
   and H_{I_d,N}, with a clearly stated order of limits in N and d.
3. Establish tightness of the empirical spectral measures.
4. Only then seek subsequential or full weak convergence.
5. Investigate whether the limiting object is compatible with the
   FDSP₂ derivative-coordinate filtration.

No AHVRPNT zero-measure identification, P-admission, numerical
algebraic independence, or OZDI consequence is asserted.

No Lean compilation, worker submission, or kernel verification is claimed.
