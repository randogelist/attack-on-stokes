# PP-B1 — paired functional independence: PRELEAN

Status: partial derivation complete; full joint PP-B1 remains OPEN and is not PRELEAN ADMISSIBLE.
Target: PARTIAL_PARTIAL_SCHANUEL.
Input: FDSP2_HYPERTRANSCENDENCE_GERMS and the common-domain branch holomorphy results.

## 1. What the existing anchor actually gives

For every k, the branch germs f_k are algebraically independent over C as a subfamily of FDSP2_HYPERTRANSCENDENCE_GERMS. In particular each f_k is nonconstant. The anchor does not contain exp(f_k), so it does not establish joint independence of all pairs (f_k, exp(f_k)).

## 2. A provable local paired theorem

Claim: if U⊂C is connected and open and f:U→C is holomorphic and nonconstant, then f and exp(f) are algebraically independent over C.

Proof. Suppose P(f(z), exp(f(z)))=0 for a polynomial P(X,Y)∈C[X,Y]. Since f is nonconstant and holomorphic, the open mapping theorem says f(U) contains a nonempty open subset V⊂C. Thus the entire function F(w)=P(w,exp(w)) vanishes on V and hence identically on C.

Write P(X,Y)=Σ_{j=0}^m p_j(X)Y^j, with p_m≠0. Then

  Σ_{j=0}^m p_j(w) exp(jw)=0 for all w∈C.

Set w=t real and divide by exp(mt):

  p_m(t) = -Σ_{j<m} p_j(t) exp(-(m-j)t).

The right-hand side tends to zero as t→+∞, because each polynomial times a decaying exponential tends to zero. Therefore p_m(t)→0. A nonzero polynomial cannot tend to zero at +∞. Contradiction. (If m=0, the identity p₀=0 is already impossible.)

Consequently P=0. This proves AlgebraicIndependent C (fun b => if b then exp(f) else f) for the two-element family.

## 3. Application to each FDSP₂ branch

For each k, the existing branchGerms_independent theorem implies branchGerm k is nonconstant: an algebraically independent singleton cannot be algebraic over C, while a constant germ is algebraic over C.

BranchHolomorphy supplies a holomorphic representative on Dρ. Since Dρ is connected, if that representative were constant then its right-half-plane germ would be constant, contradicting singleton algebraic independence.

Applying §2 gives, for each fixed k, algebraic independence over C of the pair (f_k, exp(f_k)) as analytic functions/germs on the connected domain.

This is a genuine PP-B1 subresult, but only pair-by-pair.

## 4. Why this does not prove full paired-family independence

Pairwise algebraic independence does not imply joint algebraic independence across different k. Even algebraic independence of the whole family (f_k) does not suffice.

Counterexample pattern: let f₁(z)=z and f₂(z)=Log(1+exp(z)) on a sufficiently small simply connected domain avoiding zeros of 1+exp(z), with a fixed analytic logarithm branch. Then f₁ and f₂ can be algebraically independent over C, while

  exp(f₂)=1+exp(f₁),

so the four-element family {f₁, exp(f₁), f₂, exp(f₂)} is algebraically dependent.

Thus no valid argument can infer full PP-B1 merely from FDSP2_HYPERTRANSCENDENCE_GERMS plus individual nonconstancy.

## 5. Revised PP-B1 decomposition

- PP-B1a: for every k, the pair (f_k, exp(f_k)) is algebraically independent over C. On-paper derivation complete; Lean implementation and pinned API audit remain.
- PP-B1b: the full family {f_k, exp(f_k): k∈N} is jointly algebraically independent over C. OPEN; requires an additional structural theorem about the particular FDSP₂ functions.

PP-B1a is enough for a weaker target asserting simultaneous pairwise numerical independence (each pair separately) outside one countable exceptional set. It is not enough for the current full PARTIAL_PARTIAL_SCHANUEL target, which demands joint independence of all 2|I| observations for every finite I.

## 6. Next formalization route

1. Prove a reusable theorem `analytic_pair_exp_algebraicIndependent`: nonconstant `AnalyticOnNhd` function on a connected open complex domain gives algebraic independence of f and exp∘f over C.
2. Extract nonconstancy of each branch function from `branchGerms_independent` and analytic identity transfer.
3. Instantiate the theorem for every k.
4. Separately investigate PP-B1b using FDSP₂-specific asymptotic/shift structure. Do not use the single-derivation Ax theorem as if its rank were n; its rank contribution is at most one.
5. Do not mark full PP-B1 PRELEAN ADMISSIBLE until PP-B1b is proved.

## 7. Evidence status

No CI submission in this step. No native verification. No bridge closure signal. Full target remains A-Tierable-potential.
## 8. Strongest currently defensible replacement target: pairwise numerical Schanuel

The full PP target asks for joint independence across all k. PP-B1b is open. Do not block all progress on it: the pairwise theorem PP-B1a supports a distinct weaker target.

Define PAIRWISE_PARTIAL_SCHANUEL as follows. There is one countable E⊂Dρ such that for every s∈Dρ\\E and every k∈ℕ,

  AlgebraicIndependent ℚ (fun b : Bool => if b then exp(f_k(s)) else f_k(s)).

Equivalently, for every k,

  trdeg_ℚ ℚ(f_k(s), exp(f_k(s))) = 2.

### Proof of one common exceptional set

Index tests by pairs (k,P), where k∈ℕ and P∈MvPolynomial (Fin 2) ℚ is nonzero. This index type is countable: ℕ is countable and the rational polynomial type in two variables is countable. For each (k,P), define

  g_(k,P)(s) = P(f_k(s), exp(f_k(s))).

Branch holomorphy and closure of analytic functions under polynomial evaluation make g_(k,P) analytic on Dρ. PP-B1a says the pair (f_k,exp(f_k)) is algebraically independent over ℂ as analytic functions, so every nonzero rational P gives a function g_(k,P) that is not identically zero. Its zero set is discrete and countable. The countable union over (k,P) is countable. Outside that union, no nonzero rational polynomial vanishes at any pair, which is exactly algebraic independence over ℚ for every k simultaneously.

This argument uses the existing analytic-zero and polynomial-countability infrastructure, but the current `rational_polynomial_exclusion_complete` is indexed by a single countable observation family and all polynomials in that family. Here the index is a countable disjoint union of per-k two-variable polynomial spaces. A small adapter lemma or an equivalent `Countable` instance/encoding is required.

### Why it is strictly weaker

PAIRWISE_PARTIAL_SCHANUEL does not imply full PARTIAL_PARTIAL_SCHANUEL. It proves each two-element pair independently, but it does not rule out polynomial relations involving observations from distinct indices.

## 9. PP-B1b structural avenues — none currently proved

Potential routes specific to the FDSP₂ shifts:

1. **Asymptotic separation:** derive uniform expansions of f_k(σ+it) as the real part tends to +∞, with coefficients carrying distinct phase characters n^{-2πiρk}. Then show a finite polynomial relation among f_k and exp(f_k) has a uniquely dominant asymptotic term. This requires a rigorous ordering/noncancellation theorem; distinct phases alone are insufficient.
2. **Differential-algebraic route:** use D(exp f_k)=exp(f_k)Df_k and prove an appropriate multi-function Ax-type inequality. The ordinary one-derivation Ax theorem contributes derivative-matrix rank at most one, so it cannot by itself yield the full 2|I| independence.
3. **Exponential-polynomial independence:** prove that the specific FDSP₂ functions satisfy no nontrivial algebraic relation P(f_1,…,f_n,exp f_1,…,exp f_n)=0. This is essentially PP-B1b itself and needs an independent structural argument, not a restatement.

At present no one of these routes is complete. Do not label PP-B1b PRELEAN ADMISSIBLE.

## 10. Updated decision

- PP-B1a: complete on-paper proof for each individual pair; Lean formalization and pinned API audit remain.
- PAIRWISE_PARTIAL_SCHANUEL: A-Tierable-potential, with a complete exceptional-set proof plan conditional only on PP-B1a and the already developed analytic-zero machinery.
- PP-B1b: OPEN.
- Full PARTIAL_PARTIAL_SCHANUEL: A-Tierable-potential, not PRELEAN ADMISSIBLE.

Next implementation unit: create a dedicated pairwise target and formalize the generic theorem `nonconstant_analytic_pair_exp_algInd`, then construct the countable exceptional set indexed by (k,P). Keep it separate from the full paired-family target.
## 11. Pairwise specialization source prepared

`../PARTIAL_PARTIAL_SCHANUEL/PairwiseSpecialization.lean` now defines the two-observation family indexed by `Fin 2`, proves polynomial evaluation holomorphy using the existing structural-induction lemma, and constructs one countable exceptional set for all branch indices k and all nonzero rational two-variable polynomials.

The only nontriviality premise is explicit:

  ∀ k P, P ≠ 0 → ∃ s ∈ Dρ, P(f_k(s), exp(f_k(s))) ≠ 0.

This premise is exactly the pairwise functional algebraic-independence obligation. It is not inferred from the existing branch-value independence theorem. The construction indexes tests by `ℕ × {P // P ≠ 0}`, making the test family countable.

Thus the source isolates the remaining proof obligation cleanly: prove pairwise analytic independence for each k, then instantiate `hNonzero`. The common-exceptional-set step is already assembled conditionally.

PRELEAN status: the pairwise specialization assembly is structurally prepared, but not yet admissible for CI because the pairwise analytic independence theorem has not yet been formalized in Lean and the new source has not been checked against the exact Lake target. No CI admission or closure signal.