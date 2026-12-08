# FRONTDOOR_SPECIALISATION_1 — source audit

## 1. Parent FRONTDOOR source

The exact parent theorem is

~~~lean
NumberTheory.Frontdoor.frontdoor_native
  (b : ℕ) (hb : 2 ≤ b) : NumberTheory.Frontdoor.Statement b
~~~

Relevant project files:

- ../FRONTDOOR.md: exact mathematical definition of \(H_{b,s}\), its digit bounds, irrationality witnesses, and Hausdorff dimensions.
- ../FRONTDOOR_SPINE.md: native proof spine, unique coding, critical-measure scale, and certification record.
- ../Frontdoor/Definitions.lean: exact Lean indexing of denom, ratio, weight, alphabet, value, and H.
- ../Frontdoor/ProjectAssembly.lean: public theorem assembly.

The parent FRONTDOOR theorem is not modified by this specialization.

## 2. Uploaded spectral source

Source: Zetahyperbolic (3) (1) (1).pdf (uploaded project PDF, 52 pages).

The following are source-supported:

| Source location | Supported result | Use in this spine |
|---|---|---|
| Theorem 5.1 | Two-variable Beukers measure for \(\zeta(7)\), diagonal zeta moments and rational off-diagonal moments | Base moment functional |
| Theorem 5.2 | Dual hyperbolic pencil and infinite-rank Krein decomposition | Positive spectral architecture |
| Theorem 6.1 | Divided-difference p-adic valuation law and nondegenerate local pole blocks | Local residue data |
| Theorem 6.3(1) | For prime \(q\ge5\), \(K=2q-1\), an explicit determinant has \(v_q=-7q\) | Finite prime-scale nonvanishing |
| Theorem 6.3(2) | Explicit rational positive subspace \(V_K^+\), dimension at least \(h\), with a positive Gram form and exponential determinant upper bound | Positive side of the proposed intersection |
| Theorem 6.7 | Arbitrary finite multi-weight two-variable Beukers Krein decomposition | Multi-weight extension route |
| Theorem 6.9 | Triple-pole and multi-weight Hankel determinant extensions | Higher-pole arithmetic route |
| Theorem 6.10(2) | For polynomially bounded integer coefficient matrices, the quadratic exponential growth rate of \(\det(C_KC_K^T)\) vanishes | Height control for large subspaces |
| Section 7, open problem (2) | Explicitly proposes combining p-adic residue-annihilating polynomial subspaces with \(V_K^+\) for algebraic independence | Motivation for the new intersection |

## 3. What the source does not establish

The uploaded paper does not provide:

1. a completed family \(C_{p,K}\) of residue-annihilating rational subspaces with a dimension theorem;
2. the source-side rank lower bound for the actual intersections \(V_K^+\cap C_{p,K}\), with the coefficient-height bounds required downstream;
3. a prime-indexed sequence of limiting probability measures \(\nu_p\);
4. persistence of p-adic determinant fingerprints in the real limiting spectral moments;
5. linear independence of the centered covariance measures used in WX05;
6. FRONTDOOR-generic algebraic independence of the deformed resolvent functions.

The fixed-prime sequence in WX03 is a formal consequence of the WX02 rank lower bound once that bound holds for every sufficiently large admissible truncation. The paper does not establish that rank lower bound. The present specialization develops the paper's proposed intersection direction; it must not report it as already proved.

## 4. Important fixed-prime scaling boundary

The source's Theorem 6.1(2)–(3) treats a prime in the outer range \(K/2<p\le K\). Theorem 6.3(1) chooses \(K=2p-1\). These finite prime/truncation-scale results do not themselves give a fixed-\(p\), \(K\to\infty\) family.

The missing source-side step is the WX02 estimate

\[
\dim(V_{7h}^{+}\cap\ker\mathfrak r_{p,7h})
\ge 7\kappa_p h
\]

for every sufficiently large admissible \(h\), with \(\kappa_p>0\). Once this is established, WX03 follows by choosing \(h_p(n)=h_0(p)+n+2\). If only a cofinal admissible subsequence is available, the interface must encode that selector rather than claiming the stronger all-large-\(h\) bound.

## 5. AX source audit

The project defines HVRPositiveResolvent, HVRBernsteinGrowth, PrincipalAHVR, and PrincipalAHVRPNT in langlands-assembly/LanglandsAssembly/NativeEndpoints.lean; their copied AX endpoint declarations are in ATierableAxiomEndpoints.lean.

These are explicit abstract contracts. In particular:

- HVRPositiveResolvent gives one probability measure, moments, and a resolvent identity.
- PrincipalAHVR gives one abstract self-adjoint/operator and determinant realization.
- PrincipalAHVRPNT gives one principal prime-statistic reconstruction.

They do not definitionally provide the family \((\nu_p)_{p\in\mathcal P_0}\). A family lift and exact primewise identification are required before these AX inputs can be cited as supplying the prime-local measures.

AX_SOLOBOLO_ODD_ZETA_EQUIVALENCE is a separate proposition-valued odd-zeta Gram input. It is not a field of the AxiomEndpointBatch, and it is not needed for the elementary FRONTDOOR genericity reduction once the prime-local measures and covariance-rank input are supplied.

## The source also does not provide a fixed-prime lower bound for the relative-pencil trace

\[
\operatorname{tr}\!\left(M_{p,n}^{-1/2}G_{p,n}M_{p,n}^{-1/2}\right)
\]

or the equivalent linear effective-rank estimate needed by the trace-normalized WX04 compactification. The uniform Frobenius bound only controls the second spectral moment from above; it does not prevent concentration in \(o(d_{p,n})\) eigen-directions. The exact missing implication and counterexample are recorded in WX_PRIME_LOCAL_SPECTRAL_LIMIT/EFFECTIVE_RANK_NORMALIZATION.md.

6. Evidence classification

- Parent FRONTDOOR: retain its existing A-Tier evidence.
- This specialization: B-Tier derivation only.
- WX01–WX02 and WX04–WX09: open unless separately proved and evidenced.
- WX03: formal consequence of the WX02 rank_lower interface; Derived_uncompiled.lean is prepared and wired into the opt-in package but has no native compilation evidence.
- No Lean compilation, kernel audit, final certification, database admission, or publication is claimed for this specialization.
