# PS-B2.2 — simultaneous countable specialization of the value family

Status: PRELEAN DESIGN / revised Ax-free route.  
Target: PARTIAL_SCHANUEL.  
Depends on: FDSP₂ branch-germ independence, common-domain analyticity, and PS-B2.1 only.  
Does not depend on PS09, PS10, PS11, or Ax.

## 1. Exact endpoint

Construct one countable set E_V subset D_rho such that, for every s₀ in D_rho  E_V, the numerical sequence

  z_k := f_k(s₀)

is algebraically independent over Q:

  AlgebraicIndependent Q (fun k => f_k(s₀)).

This immediately implies rational linear independence.

## 2. Finite polynomial tests

For each finite set I subset N, let Q[X_i : i in I] denote the corresponding finite-variable polynomial ring. For each nonzero polynomial P in this ring, define

  g_{I,P}(s) := P((f_i(s))_{i in I}).

The existing source theorem `branchGerms_independent` states algebraic independence over C of the full analytic-germ family k ↦ germ(f_k). Therefore, for every nonzero P, the right-half-plane germ of g_{I,P} is nonzero.

The exact domain-transfer lemma must then show that g_{I,P} is not identically zero on the connected common domain D_rho. This uses the established rightHalf/codiscrete analytic identity transfer, not a new Ax argument.

By closure of analytic functions under finite sums, products and scalar multiplication, g_{I,P} is analytic on D_rho.

## 3. Countable exceptional set

Let T be the dependent sum of:
- finite supports I : Finset N;
- nonzero polynomials P over Q in the finite variable type I.

T is countable because Finset N is countable, Q is countable, and every finite-variable polynomial is a finite-support coefficient function over a countable type.

For each (I,P) in T, define

  Z_{I,P} := {s in D_rho | g_{I,P}(s)=0}.

Since g_{I,P} is analytic and not identically zero on connected D_rho, PS-B2.1 gives Countable Z_{I,P}.

Set

  E_V := ⋃ (I,P) in T, Z_{I,P}.

Countable union of countable sets gives Countable E_V. By construction E_V subset D_rho.

## 4. Specialization outside E_V

Fix s₀ in D_rho  E_V. Suppose a nonzero rational polynomial P in finitely many coordinates satisfies

  P(z_{i_1},...,z_{i_n})=0.

Then s₀ belongs to Z_{I,P}, hence to E_V, contradiction.

Thus every nonzero rational polynomial in every finite subfamily evaluates nonzero. This is precisely algebraic independence of the full numerical sequence over Q.

Rational linear independence is a special case: a nonzero rational linear relation is a nonzero degree-one polynomial relation.

## 5. Important correction to the former construction

Do not index arbitrary mixed observation subsets J and then test every polynomial on J: dependent J can make a polynomial test identically zero. The revised value-only construction avoids this defect because every finite subset of the value family is already algebraically independent by `branchGerms_independent`.

Do not choose Ax-selected subsets here. The finite mixed rank theorem belongs to Lane M in SPINE_LAYOUT.md. Ax is not an input to this specialization theorem.

## 6. Formalization checklist

1. Confirm the exact type and theorem signature of `branchGerms_independent` in the current source.
2. Prove the polynomial-evaluation/germ compatibility for the finite value family.
3. Transfer nonzero rightHalf germs to nonzero analytic functions on D_rho using the identity theorem.
4. Instantiate PS-B2.1 for each g_{I,P}.
5. Define the dependent-sum index type T and prove it countable.
6. Form E_V and prove countability and subset D_rho.
7. Prove the outside-E_V specialization theorem for every finite polynomial test.
8. State full-sequence algebraic independence using the pinned Mathlib definition.

No unverified Ax provider, meromorphic differential-field result, or global research axiom may be introduced into this lane.

## 7. Evidence status

This is a paper-level dependency reduction and PRELEAN specification. It is not yet a Lean-checked theorem. No native submission, bridge closure, or `!=!` signal is claimed.
