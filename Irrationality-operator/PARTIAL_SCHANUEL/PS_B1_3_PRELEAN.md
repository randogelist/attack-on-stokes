# PS-B1.3 — Ax differential inequality and finite observation extraction (prelean)

Status: PRELEAN DESIGN; PS-B1.1 and PS-B1.2 remain open.  
Target: PARTIAL_SCHANUEL.  
External source: James Ax, “On Schanuel's Conjectures,” Annals of Mathematics 93 (1971), 252–268.

## 1. Exact one-derivation statement required

Let (K,D) be a differential field of characteristic zero with constant field C. Let n≥1, x₁,…,xₙ∈K and y₁,…,yₙ∈Kˣ satisfy:

1. x₁,…,xₙ are Q-linearly independent modulo C;
2. D(yᵢ)=yᵢ D(xᵢ) for every i.

The one-derivation Ax inequality is

  trdeg_C C(x₁,…,xₙ,y₁,…,yₙ) ≥ n + rank_K(Dx₁,…,Dxₙ),

where the rank term is the rank of the 1×n derivative matrix. If at least one D(xᵢ) is nonzero, this rank is 1, giving

  trdeg_C C(x₁,…,xₙ,y₁,…,yₙ) ≥ n+1.

Do not replace the rank by n. The one-derivation matrix has rank at most one.

## 2. Application to the FDSP₂ family

For a nonempty finite I⊂ℕ, let xᵢ be the image in Kρ of the FDSP₂ branch function fᵢ, and let yᵢ be the image of exp(fᵢ).

PS-B1.1 supplies the differential field (Kρ,D). PS-B1.2 supplies Const(Kρ)=ℂ and Q-linear independence modulo ℂ.

The analytic chain rule gives

  D(yᵢ)=D(exp(fᵢ))=exp(fᵢ)D(fᵢ)=yᵢD(xᵢ).

Each xᵢ is nonconstant: the FDSP₂ branch family is algebraically independent over ℂ, so no individual branch germ is constant. By the constant-field identity, D(xᵢ)≠0. Thus the derivative row is nonzero and has rank exactly one.

Ax therefore yields

  trdeg_ℂ ℂ(xᵢ,exp(xᵢ):i∈I) ≥ |I|+1.

## 3. Finite observation selection

The existing `AxFiniteObservationProvider.finite_bound` asks for a set J⊆branchSupport(I) with card J=|I|+1 whose corresponding observations are algebraically independent over ℂ as right-half-plane germs.

From the Ax transcendence-degree bound, choose |I|+1 algebraically independent elements among the 2|I| generators {xᵢ,yᵢ}. This is the finite matroid/exchange step. The formal proof should use the finite-generator transcendence-degree API, not an informal cardinality argument.

Then transfer algebraic independence from Kρ to the right-half-plane germ field:

- A polynomial relation among the right-half-plane germs means the corresponding analytic polynomial combination vanishes on a sufficiently far-right half-plane.
- That polynomial combination is analytic on the connected common domain Dρ.
- The analytic identity theorem extends the vanishing to all of Dρ.
- Hence it is zero as an element of Kρ, contradicting the selected algebraic independence there.

This proves the exact `finite_bound` output expected by `AxFiniteObservationProvider`.

## 4. Formal theorem-input boundary

The classical Ax differential theorem is a published theorem, not a conjecture. However, the current pinned Mathlib source tree does not provide a formal Ax theorem declaration.

Therefore the Lean architecture must choose explicitly between:

A. formally proving/porting the exact Ax theorem into a separately audited module; or

B. making the exact one-derivation Ax theorem an explicit theorem parameter to a conditional PARTIAL_SCHANUEL result.

Do not introduce a global `axiom`, `sorry`, or `admit`. If route B is used, name and document the exact external theorem hypothesis in the theorem statement. The resulting endpoint is conditional on Ax's theorem formalization; it is not an unconditional kernel proof of Ax.

The existing `AxFiniteObservationProvider` is an explicit interface, but its current finite-bound proposition is already the desired consequence. To make the bridge auditable, replace the opaque provider with the exact differential-field Ax theorem parameter plus a proved application theorem.

## 5. What the +1 does and does not mean

For each nonempty finite I, the result gives at least |I|+1 algebraically independent elements selected from the 2|I| observations fᵢ and exp(fᵢ). It does not assert that all 2|I| observations are algebraically independent.

The +1 is exactly the one-derivation rank contribution. A stronger 2|I| bound would require additional independent derivations/rank and is not justified by this setup.

## 6. Status

- Exact mathematical rank contribution: identified as 1 for the one-derivation setting, once nonzero derivatives are proved from PS-B1.2.
- Ax application: paper-level route specified.
- Finite selection: requires the pinned Mathlib finite transcendence-degree API.
- Transfer Kρ → rightHalf germs: identity-theorem proof specified.
- Formal Ax theorem source: not found in current Mathlib; explicit theorem parameter or separate formalization required.
- PS-B1.3: OPEN; no CI admission; no `!=!` signal.