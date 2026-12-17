# PS-B2.2 — one simultaneous countable exceptional set (prelean)

Status: PRELEAN DESIGN.  
Target: PARTIAL_SCHANUEL.  
Depends on: PS-B1.2, PS-B1.3, PS-B2.1.

## 1. Exact endpoint

Construct one set E⊆Dρ such that:

- E is countable;
- every point outside E preserves every selected finite algebraically independent observation family;
- every point outside E preserves rational linear independence of all branch values.

This single E must work simultaneously for all finite branch sets I⊂ℕ.

## 2. Finite-observation exceptional sets

For each nonempty finite I, the Ax provider gives at least one J⊆branchSupport(I) with |J|=|I|+1 and functional algebraic independence over ℂ.

Define the countable index set T of all triples (I,J,P) such that:

- I is a nonempty finite subset of ℕ;
- J is a finite subset of Nat⊕Nat, J⊆branchSupport(I), and |J|=|I|+1;
- P is a nonzero polynomial over ℚ in variables indexed by J.

One may restrict T to those J supplied by the Ax provider, using a fixed choice function I↦J_I. The unrestricted T is also countable and avoids choosing representatives.

For each (I,J,P)∈T define the analytic function

  g_{I,J,P}(s) = P((branchObservationFunction(j,s))_{j∈J}).

By PS-B1.3, the observations indexed by J are algebraically independent over ℂ as analytic germs. Hence g_{I,J,P} is not identically zero. By PS-B2.1 its zero set Z_{I,J,P} is countable.

Let E_alg be the union of all Z_{I,J,P}. Since T is countable and each zero set is countable, E_alg is countable.

## 3. Rational-linear exceptional sets

For each nonzero finitely supported vector q:ℕ→ℚ, define

  r_q(s) = ∑ k, q(k) f_k(s).

By PS-B1.2, the branch family is Q-linearly independent modulo constants. In particular r_q is not identically zero. It is analytic on Dρ, so PS-B2.1 gives a countable zero set Z_q.

The set QFin of nonzero finitely supported rational vectors is countable: it is the countable union over finite supports of finite products of ℚ.

Let E_Q be the union of all Z_q. Then E_Q is countable.

## 4. Simultaneous exceptional set

Set

  E := E_alg ∪ E_Q.

Then E is countable and E⊆Dρ. For every s₀∈Dρ\E:

1. every selected J for every finite I remains algebraically independent after evaluation at s₀ over ℚ;
2. no nonzero finite rational linear combination of the values f_k(s₀) vanishes.

Therefore the same s₀ simultaneously satisfies all finite PARTIAL_SCHANUEL bounds and universal rational linear independence.

## 5. Formal countability details

Use:

- `Set.Countable` closure under countable unions (`Set.Countable.biUnion` or the pinned equivalent);
- countability of `Finset ℕ` and `Finset (Nat ⊕ Nat)`;
- countability of ℚ and finite-support functions into ℚ;
- countability of finite-variable polynomial rings over ℚ.

Avoid an unindexed informal phrase “union over all polynomials”: define the index type explicitly as a dependent sum over I, J and the corresponding finite polynomial type, then prove it countable.

## 6. Status

PS-B2.2 is not closed. Its derivation is complete modulo the exact pinned countability API and the proved PS-B1.2/B1.3/B2.1 endpoints. No CI request or `!=!` signal has been issued for this bridge.

## 7. CORRECTION — universal admissible finite families

The unrestricted triples in section 2 are not valid: a dependent J can give an identically zero polynomial test. Replace that construction by the subtype of finite J for which the observation germs are algebraically independent over C. For each such J use every nonzero rational MvPolynomial indexed by the subtype J. The dependent sum of these countable types is countable. Each polynomial test is analytic and nonzero on the domain: otherwise its germ is zero, contradicting independence, since the right-half filter eventually lies in the domain and Q embeds injectively into C. PS-B2.1 gives countable zeros. Their union E is countable and contained in the domain. Outside E every admissible finite family specializes independently over Q. The compiled branch independence supplies every finite family of inl labels, so rational linear independence follows from the same E, with no separate linear exceptional set. Ax is only needed to supply J of size |I|+1, not to construct E. This supersedes sections 2–4 without changing the frozen endpoint. PRELEAN only; no native verification.
