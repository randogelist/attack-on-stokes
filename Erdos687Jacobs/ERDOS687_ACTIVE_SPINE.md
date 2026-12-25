# Erdős 687 — active proof spine

**Branch:** `main`  
**Target:** Maier–Pomerance / FormalConjectures Erdős 687  
**Mode:** B-Tier  
**Spine revision:** 2026-12-25

## 1. Terminal theorem

Let (Y(x)) be the maximum interval length covered by one selected residue class modulo each prime (p\le x). The selected LeftToSolve parent endpoint is

[
\exists C\ge0,\qquad
Y(x)=O\!\left(x(\log x)^2(\log\log x)^C\right).
]

The already compiled Lean reduction
`erdos687_maier_pomerance_of_parent`
maps this parent estimate to the all-(\varepsilon) Maier–Pomerance statement. The stronger child (Y(x)=O(x\log^2x)) is optional.

## 2. Canonical spine

```text
CX / standard arithmetic inputs
  |-- arbitrary-prime initial survivor lower bound (explicit source theorem)
  |-- PNT + Mertens product
  |
  v
D12: UNIFORM SURVIVOR OCCUPANCY / FIRST-REMOVAL ESTIMATE [WX]
  |   |R_p| <= |S_(p-1)|/p + e_p, uniformly in prior residue choices,
  |   with weighted errors below a fixed fraction of the Mertens main term.
  |
  v
D16: multiplicative first-removal recurrence [Lean source prepared]
  |
  v
Uniform finite survivor certificate [CX interface]
  |
  v
D05: selected LeftToSolve parent estimate
  |
  v
Lean-verified parent-to-Maier–Pomerance reduction
  |
  v
Erdős 687
```

**Active primitive WX count: 1.** D05 is the terminal goal served by D12, not an independent primitive obligation.

## 3. Exact recurrence

For stages ((\alpha_i,e_i)), define

[
F=\prod_i(1-\alpha_i),\qquad
E=\sum_i e_i\prod_{j>i}(1-\alpha_j).
]

The exact recurrence is

[
S_{\rm final}=S_0F-E.
]

Thus (E<S_0F) guarantees positive final mass.

Lean source:
[`OccupancyRecurrence.lean`](Erdos687Jacobs/Spine/OccupancyRecurrence.lean)

Declarations:
- `occupancyFactor`
- `occupancyError`
- `occupancyRun`
- `occupancyRun_eq`
- `occupancyRun_nonneg_of_budget`

This proves the finite algebra of D16 in source. Native compilation is not yet observed.

## 4. Conditional formal closure

New Lean module:
[`ConditionalClosure.lean`](Erdos687Jacobs/Spine/ConditionalClosure.lean)

Explicit input:
`Spine.D12Input`, containing:
- A uniform finite survivor certificate for every (x\ge2) and every arbitrary residue assignment.
- A bound (B(x)) with (B(x)=O(x\log^2x(\log\log x)^C)) for one fixed (C\ge0).

Package-root theorem:
`Erdos687Jacobs.ERDOS687_D12_CONDITIONAL_CLOSURE`.

The source chain is:
```text
D12Input
  -> notCovered_of_survivor
  -> Y_le_D12_bound
  -> conditional_parent_of_D12
  -> conditional_maier_pomerance_of_D12
  -> ERDOS687_D12_CONDITIONAL_CLOSURE
```

This is an explicit theorem parameter, not an axiom, `sorry`, or hidden assumption. It formalizes the finite-witness endpoint of D12. It does **not** prove the stagewise occupancy estimate or derive the finite survivor certificate from the weighted (e_p) budget. That is still the unresolved arithmetic content of D12.

## 5. Provider shelf — not independent WX endpoints

| Endpoint | Role | Status |
|---|---|---|
| D15 periodic-to-short-interval transition | CRT provider for D12 | open provider |
| D21 shifted survivor energy/variance | pair-correlation provider | open provider |
| D35 short-shift autocorrelation discrepancy | autocorrelation form of D21 | open provider |
| D42 weighted gcd large-sieve | Fourier provider for D35 | open provider |
| D47 blockwise CRT | alternative provider | not selected |
| D55 rectangular CRT row error | finite identity donor | AX |
| D57–D59 rectangle error audit | quantitative limitation/provider design | AX / candidate |
| D60/D62 sifted-sequence PNT | restatement of D12 | equivalent formulation |
| D67 moving-root survivor cell | local CX-assisted result | side result |
| D68 complementary-prime-class gap | limitation of D67 | exact scope audit |

## 6. Moving-prime side branch

The FRONTIER_WITNESS moving theorem supplies special prime roots in one progression (r\equiv1\pmod q), with (q=M^k\le(\log X)^A). Taking (A>1) improves the ratio of the cited initial survivor lower bound to the selected root-family count. This yields D67 conditionally.

It does **not** control all primes (z<p\le x). D68 records the complementary-prime obstruction. Therefore D67 is not a replacement for D12 and is not on the terminal spine.

## 7. R2 packing side branch

The exact R2 packing identity rewrites the obstruction as a linear excess-occupancy budget. Pair-label uniqueness alone is insufficient. R2.H1 can be supplied conditionally by the cited survivor theorem, but R2.H2 is the same large-prime occupancy problem in a packing formulation. Keep R2 as a cross-check, not the primary spine.

## 8. Evidence ledger

- D10, D11, D14, D16, D17, D19, D20, D22–D25, D28–D31, D33–D41, D43–D46, D49–D55, D57–D58, D63, D65, D67–D68: paper-level finite identities or conditional deductions as described in the B-Tier register; AX does not itself mean native-verified.
- Parent-to-target Lean reduction: native Leaner-01 PASS, run [51697427400](https://github.com/randogelist/test/actions/runs/51697427400).
- FRONTIER_WITNESS moving arithmetic has explicit Siegel–Walfisz and translated two-form-sieve inputs; its combined moving target is not recorded as native PASS.
- New D16 and D12 conditional-closure source modules are prepared, but neither has a native compiler result.
- No proof of D12's arithmetic occupancy estimate exists in the current register.

## 9. Promotion rule

D12 moves WX→BX only after a complete on-paper derivation of the uniform occupancy estimate with the weighted error budget. The project becomes A-Tierable only when no active WX remains. A-Tierability is not Lean verification. The conditional-formal-closure signal requires a kernel-checked Lean theorem with explicit CX assumptions and a finished authorized worker result.


## 10. CONDITIONAL FORMAL CLOSURE — NATIVE KERNEL CHECK PASSED

The explicit D12-parameterized conditional closure is now native-verified.

- Request: `erdos687-d12-conditional-e01-20261225-03`
- Source commit: `b843296119a4ebdb1e4853d49c854801de0f5397`
- Scheduler commit: `e7b8555af02452690fffcc0172018d1d5ec0eb2e`
- Worker: `leaner-e-01` / Leaner-01
- Lean toolchain: Lean 4.33.0
- Run: [51702680479](https://github.com/randogelist/test/actions/runs/51702680479)
- Native target: `+Erdos687Jacobs:leanArts`
- Build: 8,713 jobs, exit code 0.
- Confirmed modules: `Spine.OccupancyRecurrence`,
  `Spine.ConditionalClosure`, package root `Erdos687Jacobs`.

The public theorem
`Erdos687Jacobs.ERDOS687_D12_CONDITIONAL_CLOSURE`
is kernel-checked with the explicit hypothesis `Spine.D12Input`.

Signal: `conditional-formal-closure`.

Scope: this closes the formal implication from the explicit finite
survivor certificate plus its growth bound to the Maier–Pomerance target.
It does NOT prove the D12 arithmetic certificate or the stagewise
uniform survivor-occupancy estimate. Those remain the single primitive
WX obligation. No unconditional Erdős 687 proof is claimed.


## 11. D84 pre-Lean preparation

Pre-Lean specification:
[ERDOS687_D84_PRELEAN.md](ERDOS687_D84_PRELEAN.md)

Pinned environment inspected:
- Lean 4.33.0.
- mathlib commit db584cd6d46c92f209a44c0f1c829460d327499d.
- Finset.powersetCard and Finset.card_powersetCard are available in the pinned Mathlib source.

D84 target:
  sum_p choose(card(H_p),2) <= choose(card(S),2),
where H_p is S intersect one arbitrary residue class modulo p, and
distinct remaining primes satisfy p*q>diam(S).

The exact theorem-1.2 cutoff can be matched by u=sqrt(y)*log(sqrt(y)):
the initial survivor theorem sieves all primes <=u, gives Y0 comparable
to y, and u^2>y. This validates the pairwise intersection hypothesis
for every remaining prime.

Correction retained:
  D84 implies total hit incidence <= K_+ + sqrt(K_+*m*(m-1)).
It does not imply o(m) when m>>K_+. The singleton budget is closed
conditionally; multi-occupancy remains WX.

No Lean source module was added in this pre-Lean pass. No local execution,
CI submission, or evidence promotion occurred.


## 12. D84/D87 pre-Lean extension

The D84 implementation plan now uses only pinned Mathlib finite-set APIs:
- Finset.card_biUnion
- Finset.card_disjiUnion
- Finset.card_powersetCard

The preferred construction is pairwise-disjoint union of the 2-element subsets of each hit fiber, embedded into S.powersetCard 2. See ERDOS687_D84_PRELEAN.md.

D87 adds an exact global difference-variance identity:
  sum_p V_p
    = |P|m + 2 sum_{d<y} r_S(d) omega_P(d)
      - m^2 sum_{p in P}1/p.
Since u^2>y, omega_P(d)<=1. Thus
  sum_p V_p <= |P|m + m(m-1) - m^2 sum_p 1/p
  = (1-log 2+o(1))m^2
in the matched cutoff range.

This is AX on paper. Applying Cauchy over primes still gives only
O(m sqrt(|P|)) for the sum of adversarial maximal-fiber discrepancies,
so it does not close D82. The next target must retain more information
about the difference multiplicities r_S(d), or directly majorize the
uncovered set.

No Lean source or CI work was added in this pre-Lean pass.
D82 remains the single active arithmetic WX.


## 13. D88–D90 pre-Lean extension

The large-prime fiber is now transposed into the residue parameter a_p:
for n=a+kp, each prior q-sieve condition becomes
a != a_q-kp (mod q).

The endpoint range is made exact by writing y+1=Kp+r with 0<=r<p:
the common complete k-window is 1,...,K-1, and the two boundary
positions k=0,K contribute at most 2 per residue.

D88 gives the exact fixed-window moment identity:
  sum_{a<p} choose(T_p^o(a),r)
    = sum_{A subset J_p, |A|=r} |G_{p,A}|.
For q>|J_p|, the r forbidden residues in the parameter a are distinct.

D89 identifies the remaining upper-sieve difficulty: fixed r leaves a
p^(1/r) loss when taking a maximum, while growing r requires a
growing-dimension sieve with a uniform level/remainder not currently
available.

D90 is the exact receiver: a uniform bound for the sum of |G_{p,A}|
strong enough to control all selected fibers across p. It remains WX.

Pre-Lean artifact:
ERDOS687_D84_PRELEAN.md, updated with exact endpoint-window
decomposition and D88–D90.
No Lean source or package imports changed; no local execution or CI.
D82 remains the single primitive arithmetic WX.


## 14. Native operator precompile plan

The user-defined precompile phase is now recorded in
ERDOS687_PRECOMPILE_ATTACHMENTS.md.

Priority donor:
  AttackOnCollatz.FiniteSquareSieve
  finiteSieveSquareSum_eq_rows
  finiteSieveSquareSum_le_energy
  largePrime_card_le_squareSum
  finiteSieveEnergy
  sieveRowCount
These provide the closest existing native square/energy operators for
the future D90 translated-residue receiver. Their current predicates are
divisibility predicates d|n, so a translated-residue CRT adapter remains
necessary.

Secondary donor:
  FrontierWitness.MovingFrame / moving_of_cells
This is only the D67 special-root side branch and does not close D82.

Deferred donor:
  GPArithmetic.M40.RR moment_spectrum / moment_wave
The transitive package graph is large and the prime progression moments
do not directly control adversarial survivor incidences.

Compatibility finding:
All candidate packages use Lean 4.33.0. Erdős currently depends on
upstream mathlib commit db584cd6..., while AttackOnCollatz and
FRONTIER_WITNESS use repository-local NativeMathlib433. A single
Finset/Powerset source file matches byte-for-byte, but this alone is not
a full cache-compatibility certificate. Do not add conflicting Mathlib
package roots or Lake dependencies before full graph reconciliation.

No precompile CI request has been submitted. The next step is to resolve
the package/cache identity and obtain a module-scoped or minimal
precompile target for the square-sieve donor. D82/D90 remains the sole
active WX.


## 15. Square-sieve donor transfer obstruction resolved at the interface level

The exact D90 transposition is now recorded in
ERDOS687_PRECOMPILE_ATTACHMENTS.md.

For fixed p and fixed offset set A, define the forbidden residue set
R_q(A)={a_q-kp mod q:k in A} and
F_{p,A}(a)=product_{q<=u prime} product_{b in R_q(A)}(a-b).
Then q|F_{p,A}(a) iff a lies in one of the translated forbidden
classes. Admissible a therefore has no small-prime divisor in this
product, giving the same logical shape as the donor's
largePrime_card_le_squareSum.

The exact row density for l=lcm(d,e) is rho(l)/l, where
rho(l)=product_{q|l} nu_q(A), nu_q(A)=|R_q(A)|.
The interval row error is at most rho(l), not 1. Thus the donor's
finite pair expansion is reusable, but its current row-error theorem
is not. The required weighted rho(l) error budget is still open.

Precompile plan remains restricted to existing native modules
FiniteReindex + FiniteSquareSieve and their dependency closure.
No precompile build has run, and the pinned provider's runtime is still
unimplemented/unverified. No ! or !! signal.
D82/D90 remains the sole active WX.


## 16. D91 correction and local-operator interface

Correction: a scalar product over all local factors does not encode the
separate congruence exclusions, because a factor associated with q'
can be divisible by q. The scalar reduction in the first D91 draft is
withdrawn.

The valid interface is the family F_q(a)=product_{k in A}(a-b_{q,k})
with q|F_q(a) iff a lies in one of the forbidden residue classes modulo q.
Admissibility is the vector of local conditions q∤F_q(a), not avoidance
of small prime divisors of one scalar integer.

The square-sieve donor therefore needs a multi-modulus local predicate
and a re-proved pointwise majorant. The exact CRT row density and
rho(l) error analysis remain valid. See
ERDOS687_PRECOMPILE_ATTACHMENTS.md §§12–16.

This is a material correction, not closure. The existing native
FiniteSquareSieve operators remain precompile candidates, but their
integer-divisibility majorant is not yet attached to the local vector
predicate.


## 17. D94 generic CRT row operator and revised precompile root

The precompile target is now AttackOnCollatz.SieveCRT, not only
FiniteSquareSieve. The import closure includes SieveEnergy,
FiniteSquareSieve, FiniteReindex, Inputs and Definitions.

The exact donor operator intervalResidue_error_le_one(X,M,s) bounds
one residue class count in [1,X] by X/M with absolute error at most 1.
For a finite set R of rho distinct residues modulo M, the classes are
disjoint; summing gives
  |count({n<=X : n mod M in R}) - X*rho/M| <= rho.
This is exactly the D92 row-error shape after CRT, with
  rho = product_{q|M} nu_q(A).

Thus the interval/CRT counting part of the transfer is available as
native source. The remaining arithmetic work is the weighted Selberg
error sum and a valid multi-residue pointwise majorant.

The isolated harness root is updated to SieveCRT. SieveCRT and
SieveEnergy are source candidates, not native PASS. No precompile
has run; no ! or !! signal.


## 18. D94–D98 pre-Lean update

D94 gives an exact diagonalization for the variable local density
g_q=nu_q(A)/q:
  Q_A(w)=sum_{r in D} h(r)
    (sum_{d:r|d} w_d*g(d/r))^2,
  h(r)=product_{q|r}g_q(1-g_q).
The optimal normalized main quadratic form is 1/G_A, where
  G_A=sum_{r in D}product_{q|r}g_q/(1-g_q).
This generalizes the native AttackOnCollatz one-dimensional energy
diagonalization and has a structural analogue in FrontierPrime.SW
SplitWeights Gram/Inversion.

D96 correction: the |w_d|<=1 claim applies only to full Boolean support,
not truncated level support. The valid truncated bound is
product_{q|d}(1-g_q)^(-1).

D97 replaces the crude CRT row error by exact initial-segment
discrepancy:
  |R∩[0,s)| - s|R|/l.
D98 factors the Fourier transform of the CRT product set into local
Fourier coefficients of the offset set A at nonzero frequencies.

The remaining WX is now sharply expressed as a uniform aggregate
product-Fourier discrepancy estimate (or an error-aware weight
optimization) strong enough for D90. No such estimate has yet been
proved.

Precompile donor inventory:
  AttackOnCollatz.SieveCRT/SieveEnergy/FiniteSquareSieve
  FrontierPrime.SW.SplitWeights.Gram/Inversion
No worker build or cache receipt exists. No ! or !! signal.


## 19. D99–D100 pre-Lean update

D99 gives the exact centered Parseval formula for the initial-segment
discrepancy of a CRT product residue set:
  sum_s |Delta(s)-mean Delta|^2
    = (1/l) sum_{h=1}^{l-1}|Rhat(h)|^2/(4 sin^2(pi*h/l)).
The centering term is necessary because the cyclic prefix sum has a
nonzero-frequency inverse but an undetermined mean.

D100 identifies the exact RR connection: average Delta(p mod l) over
the prime family by expanding in additive characters and bounding
sum_p e_l(hp), uniformly across the lcm support. RR/M40 currently
provides a smoothed integrated progression estimate, not this
unsmoothed character sum; differencing and uniform modulus-error
summation remain WX.

No precompile was executed. No cache artifact exists. No ! or !!.
D82/D90 remains the sole active arithmetic WX.


## 20. D101 exact native test fixture

The FrontierPrime.SW.SplitWeights donor is now confirmed as an exact
specialization of the D94 local-density Gram kernel:
  g_q=1/(q-1), h_q=g_q(1-g_q).
The local identity (q-2)g_q^2=h_q makes split_gram_union exactly the
tensor-product diagonalization used in D94. This is stronger than a
structural analogy and provides a native test fixture for a generic
local-density theorem with g_q=nu_q(A)/q.

Precompile batches:
  A: isolated AttackOnCollatz.SieveCRT cache workspace (only prepared).
  B: existing FRONTIER_PRIME package's SplitWeights.Inversion/Gram
     on its own Leaner cache (identified, not isolated).
  C: RR/M40 deferred.
No native worker build or cache receipt. No ! or !!.
No Lean source lines added this round: +0 Lean lines.


## 21. SieveCRT Batch A submitted for precompile

Immutable native E worker request:
  erdos687-sievecrt-precompile-e01-20261225-01
  source commit e93359c795ed25f550176565fe2bbba5b2fb3af2
  package Erdos687Jacobs/precompile-square-sieve
  target +Erdos687SquareSieveCache:leanArts
  worker leaner-e-01
  scheduler commit 3018690728a70160e20009e176a24bbdbf85678a

The harness now includes a pinned dependency manifest and its README
names the exact SieveCRT root. The immutable request was read back.
State: SUBMITTED; QUEUED/RUNNING/FINISHED not observed. No cache receipt.

Signal ! applies to this precompile-only submission. No !! signal:
the D12/D90 serious proof attempt is not running.

CI static audit found no scheduler/controller defect. The manifest
omission and stale README root were fixed before submission. No CI
polling was performed.

Lean source delta this round: +0 lines.


## 22. CI cache-foundation correction and second immutable precompile request

Static CI inspection found the first harness used NativeMathlib433 as a path dependency, while the Erdos target pins upstream mathlib at db584cd6d46c92f209a44c0f1c829460d327499d. The private controller keys compatible cache reuse on the dependency named mathlib; the first alias would be classified lean-only.

The harness now pins the exact upstream Mathlib revision and copies the full Erdos lake-manifest dependency graph. This makes the precompile target cache-compatible in principle; source API compatibility remains to be tested by the build.

Corrected immutable request:
  erdos687-sievecrt-upstream-cache-e01-20261225-02
  source 94beb816c089eefe50a7adcfd254be19688bfa3d
  package Erdos687Jacobs/precompile-square-sieve
  target +Erdos687SquareSieveCache:leanArts
  worker leaner-e-01
  scheduler commit 5915c1533abb30fcb31434c75cad8815e28670d1
  request readback 9431e2fe2537514b813a9b9874f9953f0f11dd7e

The original request remains immutable at its old source commit. Both are SUBMITTED by publication acknowledgement only; no lifecycle observation, poll, compiler receipt or cache receipt exists.

CI workflow/controller static checks found no further scheduler defect. The dependency alias mismatch was fixed in the harness.
Signal ! applies to the corrected precompile-only submission. No !!.
Lean source delta this round: +0 lines.


## 23. CI static recovery audit

Current private unified-leaner workflow, planner and native build
controller were re-read. The route is valid:
- immutable five-field request push triggers planning;
- request fields and target grammar are accepted;
- exact source commit and package directory are checked;
- assigned leaner-e-01 native E worker invokes the pinned Lake target;
- dependency and Mathlib foundation are checked before compilation.

The harness cache alias defect has been corrected to exact upstream
mathlib revision and transitive manifest. No further CI fix is indicated.
The two precompile requests remain publication-acknowledged SUBMITTED;
no polling was performed, so QUEUED/RUNNING/FINISHED are UNKNOWN.

Signal ! applies to the corrected precompile-only submission.
No !!: D12/D90 serious attempt is not running.
Lean source delta: +0 lines.


## 24. D102 exact coefficient bridge to FrontierPrime SplitWeights

The D94 optimal coefficients are exactly the native FrontierPrime.SW
splitCoef coefficients at local density g_q=1/(q-1).

The normalizer agrees:
  G_A = sum_{d in family} product_{q|d}g_q/(1-g_q)
      = sum_{d in family} product_{q|d}1/(q-2)
      = splitMass(m,J).

Möbius inversion gives
  w_d*=mu(d)/G_A * product_{q|d}(1-g_q)^(-1)
       * sum_{k:dk in D,(k,d)=1} product_{q|k}g_q/(1-g_q).
At g_q=1/(q-1), this is exactly
  paritySign(d)*splitAbove(m,J,d)/(splitMass(m,J)*splitG(d))
  = splitCoef(m,J,d).
The bijection is t=dk in the downward-closed support; splitBeta(t)
factorizes as splitBeta(d)splitBeta(k).

Thus splitCoef, split_transform, split_transform_sq, split_gram_union,
splitDiagonal and split_plan_form already implement the D94 optimizer
for the split local-density profile. The generic D94 theorem can be
proved once and specialized to the existing native module. For D90,
only the local profile changes to nu_q(A)/q; the weighted discrepancy
obstruction remains.

Batch B dependency audit:
SplitWeights.Gram transitively imports TripleWeights and Spine modules,
including Spine.Kummer -> DedekindRH.Statement from TheEndOfRH, and the
parent package requires AttackOnPrimes. It must not be mixed into the
Batch A upstream-Mathlib harness without reconciling its inherited
NativeMathlib433 graph. No Batch B request submitted.

Batch A precompile lifecycle remains unobserved since publication;
no polling. No cache receipt claimed.
Lean source delta this round: +0 lines.


## 25. D104 aggregate Fourier identity and Batch B preparation

D104 exactly reorders the D98 Fourier product after summing over all
r-element offset subsets A:
  Σ_{A⊆J,|A|=r} Π_{q∈Q} Σ_{k∈A} exp(2πi θ_q k)
  =
  Σ_{f:Q→J, |im f|≤r}
    binom(|J|-|im f|, r-|im f|)
    Π_{q∈Q} exp(2πi θ_q f(q)).
This is AX finite combinatorics. It may expose cancellation before
absolute values, but D90's A-dependent optimal weights still need a
controlled expansion in collision/image statistics. No saving claimed.

Batch B harness precompile-splitweights/ is prepared with root
FRONTIER_PRIME.SplitWeights.Gram and its exact TheEndOfRH/NativeMathlib433
closure, excluding unrelated AttackOnPrimes roots. It is not submitted:
the controller sees NativeMathlib433 as lean-only and cannot select
the Erdos upstream Mathlib cache. Need a verified native cache foundation
or original package route before submission.

Batch A SieveCRT request remains previously submitted; lifecycle has
not been observed and no cache receipt is claimed.
Lean source delta: +0 lines.
D95/D100 remains the sole active WX.


## 26. Batch B SplitWeights precompile submitted

Immutable request:
  erdos687-splitweights-gram-precompile-e01-20261225-03
  source commit 12b4940c62e683ba25ff6b48b0e0cdad9fb73856
  package Erdos687Jacobs/precompile-splitweights
  target +Erdos687SplitWeightsCache:leanArts
  worker leaner-e-01
  scheduler publication commit d2d43090f04657dfabbb54063c81c9b946b0d7a7
  request readback b9d2154fe341696c5c415e6aa8ed58e768ca0088

Batch B uses its own NativeMathlib433 + TheEndOfRH graph. It is not
claimed to reuse the upstream Mathlib cache used by Erdos687Jacobs.
The isolated root is SplitWeights.Gram and excludes AttackOnPrimes.

State is SUBMITTED by publication acknowledgement only. No lifecycle
observation, polling, compiler result or cache receipt.
Signal ! applies to Batch B precompile. No !!.
Lean source delta: +0 lines.


## 27. D105-D107 offset collision structure

D105: the translated forbidden residue set
  R_q(A)={a_q-kp mod q:k∈A}
has cardinality exactly nu_q(A)=|A mod q|, since p is invertible
mod q. The local Gram profile is independent of the arbitrary prior
labels and p; only the offset collision pattern matters.

D106: if c_q(A)=|A|-|A mod q|, then
  sum_{q<=L prime} c_q(A)log q
    <= binom(|A|,2)log L
for L>=diam(A). The proof assigns each collision defect to a pair of
offsets congruent mod q; every such q divides their nonzero difference.
This gives a deterministic weighted budget for all exceptional local
densities.

D107: on full Boolean support the D94 normalizer factorizes as
  product_{q<=u} q/(q-nu_q(A)).
For q>diam(A), nu_q=|A|; the A-dependent correction is supported only
on small prime divisors of pairwise differences. Actual truncated
support still requires a separate comparison.

The generic D94 formal interface is now smaller: finite prime index
set, local cardinalities nu_q, and downward-closed squarefree support.
The arbitrary labels are absent from the Gram theorem and enter only
the discrepancy layer.

No Lean source lines added (+0). No new precompile request this round.
Prior Batch A/B requests remain publication-acknowledged only; lifecycle
unknown and no cache receipt. D95/D100 remains the sole active WX.


## 28. D90 admitted serious attempt submitted to Leaner-01

New module: Spine/D90Attempt.lean (104 lines), imported by package root.

It proves the finite union-bound receiver:
  aggregate large-prime occupancy < initial survivor count
  => an initial survivor avoids every remaining prime residue class.

It separates the initial small-prime survivor data and growth estimate
from the remaining D90 aggregate occupancy budget. Exactly one sorry
remains, at d95_d100_large_prime_budget, the D95/D100 analytic endpoint.
The conversion from this endpoint to D12Input is explicitly proved in
the new source, subject to compilation verification.

Immutable request:
  erdos687-d90-serious-attempt-e01-20261225-04
  source 94145838cc0250eabf43e95887d24d6562d0c492
  package Erdos687Jacobs
  target +Erdos687Jacobs:leanArts
  worker leaner-e-01
  scheduler publication 6a8fd0c2fad7dd6695980189e47d37278aa88928
  exact request readback 3a41b7676d65d6ac28dffcdc673dd226df48ad68

State SUBMITTED only. No RUNNING observation; do not emit !! yet.
No polling per user workflow. This is a serious attempt submission,
not a verified compilation or closure.

Lean source delta: +104 module lines +1 root import = +105.


## 29. D90 CI/source correction and resubmission

Static inspection found and corrected:
- Missing open Filter / open scoped Asymptotics for the growth notation.
- Invalid finite-union contradiction: now explicitly constructs the
  residue-avoidance predicate from nonmembership in the biUnion.

The sole admitted arithmetic endpoint remains d95_d100_large_prime_budget.

Corrected request:
  erdos687-d90-serious-attempt-e01-20261225-05
  source d8b44c53d64830bfb2a19c5b960f5a04917e993c
  target +Erdos687Jacobs:leanArts
  worker leaner-e-01
  scheduler publication 322a8c17360423f6423d21e39c2cbcf91d14646b
  exact readback e4bcf50dbf7830e3ad5d28534075e47a2e360b2d

State SUBMITTED only. No polling, no lifecycle observation, no compiler
receipt. Do not emit !! until RUNNING is observed.

Lean source delta: +10 lines (D90Attempt 104 -> 114); package root +0.
Sorry count remains 1.


## 30. D108-D109 collision-pair normalizer improvement

D108 strengthens the collision budget. If P_q counts colliding
unordered offset pairs, then
  P_q >= r(r-nu_q)/(2nu_q),
so
  Σ_{q<=L}(c_q/nu_q)log q <= (r-1)log L.

D109 compares the actual local Selberg factor
  t_q=nu_q/(q-nu_q)
to the universal r-profile t_q^0=r/(q-r). Their ratio is exactly
  1/[(1+c_q/nu_q)(1+c_q/(q-r))].
Summing logarithmic losses gives
  E(r,L)=2r log(2r)+2(r-1)log L/log(2r).
Consequently the actual truncated normalizer dominates the large-prime
only universal normalizer by exp(-E), after discarding nonnegative
small-prime terms. This is an AX paper comparison, not a full Euler
product substitution.

D109 improves the D95 main-term input, but it does not bound the
weighted row discrepancy or D100 prime-remainder average.
D95/D100 remains the sole active WX.

Lean source delta: +0. No new cache receipt or worker lifecycle evidence.


## 31. D110 local Fourier second moment

For an N-element interval J, prime q, nonzero frequency ξ, and
z_k=e_q(ξk), the exact subset-averaged second moment is
  Σ_{A⊆J,|A|=r}|Σ_{k∈A}z_k|²
   = binom(N-2,r-2)|Σ_{k∈J}z_k|²
      + binom(N-2,r-1)N.
The derivation counts diagonal indices and ordered off-diagonal pairs.
The interval geometric sum gives an explicit bound for the remaining
term. Translation by a_q and invertible dilation by p do not change
absolute values, so it is uniform in the prior labels.

This supplies a local second-moment input for D104/D98. It does not
factor across primes because the same A is shared by every local
factor. Cross-prime product control still needs high moments,
decoupling, or collision-pattern decomposition.

D110 is AX on paper. No Lean source or precompile changes.
Lean source delta: +0. D95/D100 remains the sole active WX.


## 32. D111 cross-prime product second moment

D111 derives the exact joint moment
  Σ_{A⊆J,|A|=r} Π_{q∈Q}|Σ_{k∈A}e(θ_q k)|²
by expanding over U=Q×{+,-}, grouping maps by their exact kernel
partition, and applying partition-lattice Möbius inversion to the
injective block-label sums.

Each term factors into interval geometric sums at aggregate block
frequencies. Individual local frequencies are nonzero, but aggregate
frequencies can resonate across distinct primes; these resonant
partitions must be counted separately. No independent-prime
factorization is assumed.

D111 is an exact AX identity. The uniform weighted resonant
partition-sum estimate remains WX and is now the precise cross-prime
receiver for D100.

Lean source delta: +0. No new precompile request or cache receipt.


## 33. D111 formalization submitted to Leaner-02

New module Spine/D111Attempt.lean (49 lines), imported by package root.
It states the exact finite cross-prime second-moment identity as a sum
over signed assignments Q×Bool -> J, grouped by image with the binomial
coefficient counting r-subsets containing that image. One explicit
sorry remains at d111_cross_prime_moment_expand for the partition/
assignment rearrangement proof.

Immutable request:
  erdos687-d111-cross-prime-moment-e02-20261225-06
  source 3dc24628981f3150c71dd7ec6c1d04a8fc794607
  target +Erdos687Jacobs:leanArts
  worker leaner-e-02
  scheduler publication 31638eeb7a1024e153d61ae4460af1a046b98a79
  exact request readback 893e1d9e9f97f136019909b318fc283c06427e92

State SUBMITTED only. No lifecycle observation and no polling;
!! not yet warranted. This is the D111 formalization attempt, not
evidence of D90 arithmetic closure. The package includes the existing
separate D90 admission.

Lean source delta: +49 D111 module lines +1 root import = +50.


## 34. D111 extension-count helper pre-Lean refinement

Pinned Mathlib Powerset source provides
Finset.card_filter_powersetCard_subset. Added a proved helper
d111_count_extensions to D111Attempt.lean, counting the r-element
offset subsets containing a fixed image by
  choose(|J|-|I|, r-|I|).

The main D111 proof now has a precise four-step route:
expand products into signed assignments, swap the finite sums, count
extensions using the helper, and simplify the binomial coefficient.
The helper removes the combinatorial counting subgoal from the
remaining admitted theorem.

Current source: 63 lines, one sorry. The earlier Leaner-02 request
is immutable and targets the previous 49-line source commit; this
14-line refinement is not yet submitted or compiled.
Lean source delta this round: +14.


## 35. D111 refined source resubmitted to Leaner-02

The current 63-line D111Attempt.lean, including the proved
d111_count_extensions helper, is resubmitted under a new immutable
request. The prior 49-line request remains unchanged.

  request: erdos687-d111-cross-prime-moment-e02-20261225-07
  source: 6e4d5722b8c0bed28f773328e5f3410720ab489e
  worker: leaner-e-02
  target: +Erdos687Jacobs:leanArts
  scheduler publication: 07573395c760ab97297bf39810f44ac56ececaf1
  readback: 7ae79a9c97ae66ac6fc65c4eaf8f4ab7b7f97dc8

State SUBMITTED only. No lifecycle observation or polling. The main
D111 identity still has one sorry. This is not a verified compile.
Lean source delta on resubmission: +0 lines.


## 36. D111 exact Mathlib product-of-sums reduction

The pinned Mathlib API Finset.prod_univ_sum in
Mathlib/Algebra/BigOperators/Ring/Finset.lean exactly expands the
product of finite local Fourier sums into a sum over piFinset.
Together with Fintype.prod_sum_type for the Bool sign coordinate,
this gives the finite assignment expansion needed by D111.

The shortest proof route is now:
  product-of-sums expansion
  -> assignments whose image lies in A
  -> finite sum exchange
  -> group by image
  -> d111_count_extensions for the binomial coefficient.

This removes the need to formalize partition-lattice Möbius inversion
for D111. The dependent piFinset membership and sum reindexing remain
to be written and checked. No Lean source changed; +0 lines.


## 37. D111 latest source resubmitted to Leaner-02

  request: erdos687-d111-cross-prime-moment-e02-20261225-08
  source: 62770bb59dc250a21ae60222056556b234d8e388
  target: +Erdos687Jacobs:leanArts
  worker: leaner-e-02
  scheduler publication: e308ea3e11d7f3fb1a7fc556d149ac6b374dd236
  readback: 9ed5389aa371c3d1d2c9341e54d95addcbafecda

The submitted D111Attempt remains 63 lines with one sorry. It includes
the proved extension-count helper; the prod_univ_sum proof route is
identified but not yet implemented. State SUBMITTED only; no lifecycle
observation or polling. No compile PASS or !!.
Lean source delta on resubmission: +0.


## 38. D111 assignment expansion and image characterization implemented

D111Attempt.lean now has:
- d111_count_extensions: count r-subsets containing a fixed image;
- d111_signed_product_expand: product-of-sums expansion via pinned
  Finset.prod_univ_sum;
- d111_mem_signed_assignments_iff: piFinset membership iff assignment
  image is contained in A.

The dependent product is Fintype.piFinset, not Finset.piFinset; the
source namespace was corrected after reading the pinned Mathlib
definition and membership theorem.

Current source: 98 lines, one sorry. Remaining main proof tasks:
(1) bridge the original product of squared local sums to the signed
Bool-indexed product; (2) exchange the finite sums and group assignments
by image; (3) apply d111_count_extensions.

No Lean compilation or kernel verification. The previous Leaner-02
request binds the earlier 63-line snapshot; no new request submitted.
Lean source delta this round: +35 lines.


## 39. D111 admission-free finite identity submitted

D111Attempt.lean is now 177 lines with zero sorry. The main proof is
assembled from the signed-product bridge, pinned Mathlib prod_univ_sum,
piFinset image-membership equivalence, finite sum exchange, and the
binomial extension-count lemma.

Submitted to Leaner-02:
  request erdos687-d111-complete-finite-identity-e02-20261225-09
  source 14fa68354f28358b8ddae13479574cbdc3cab2a1
  target +Erdos687Jacobs:leanArts
  publication a35bdd9a4af539295ceff9e4ba97e47d782b57f8
  readback ab94694267b734203a1ea6afacd3465da9954b2a

State SUBMITTED only. No lifecycle observation/polling and no kernel
verification. D111 is admission-free at source level, not yet Lean PASS.
This does not close the separate D90 D95/D100 arithmetic endpoint.

Lean source delta: +79 lines (98 -> 177).


## 34. D112 generic variable-density Gram factorization

For finite prime set Q, downward-closed D⊆P(Q), and 0<g_q<1:
  K(d,e)=∏_{q∈d∪e}g_q
factors exactly as
  K(d,e)=Σ_{r⊆d∩e} h(r)g((d∪e)\r),
  h(r)=∏_{q∈r}g_q(1-g_q).

Thus
  Q(w)=Σ_{r∈D}h(r)
       (Σ_{d∈D,r⊆d}w_d g(d\r))².
Möbius inversion gives the normalized optimizer
  Q(w)≥1/G,
  G=Σ_{r∈D}∏_{q∈r}g_q/(1-g_q),
with equality at x_r=μ(r)g(r)/(h(r)G).

This is the generic D94 finite-dimensional optimizer. It specializes
to the compiled SplitWeights donor at g_q=1/(q-1), and to the Erdős
offset incidence profile g_q=ν_q(A)/q when 1≤ν_q(A)<q. Full local
density ν_q=q is handled as an empty-fiber branch.

Limitation: D112 closes only the Gram optimization. D97/D98 weighted
row discrepancy and D100 prime-remainder averaging remain open.

## 35. D90 source nomenclature and survivor-set correction

The Lean source formerly named D90Attempt was a finite first-moment
union-bound receiver, not the B-Tier D90 fixed-window high-moment
receiver. It has been renamed internally to D90UnionBound* to avoid
conflating these distinct proof routes.

Its initial survivor family is now defined exactly as the interval
[1,B(x)] sifted only by the assigned small-prime classes p≤z(x).
It is no longer an arbitrary input family capable of encoding
large-prime avoidance. Bound/cutoff/growth parameters remain inputs
and still require construction. One admitted first-moment occupancy
budget remains. The previous non-Prop theorem declarations were
changed to defs.

No compilation or kernel check was performed for this source update.
The serious D90 attempt run 51717031105 previously failed with exit 1;
it is not currently running and has no proof-pass status.

Lean source delta: +1 line (114→115).
No package-root import change.


## 36. D113-D114: CRT-idempotent resonance reduction

D113 fixes the exact Selberg receiver for the transposed fiber:
  |G_{p,A}| <= p Q_A(λ) + E_{p,A}(λ),
where Q_A is the finite local-density Gram form and E is the exact
weighted D97 prefix-discrepancy sum. D112 supplies the optimizer
Q_A=1/G_A.

D114 uses the CRT idempotents c_q=(l/q)*(l/q)^(-1 mod q) to show that
the prime-frequency coordinate modulo q is independent of every other
prime coordinate. For a second moment, the exact zero-frequency count is
  R_h(A,l)=∏_{q|l,q∤h} E_q(A) * ∏_{q|l,q|h}|A|²,
where E_q(A)=Σ_{b mod q}|A∩(b+qZ)|².
For q>diam(A), E_q(A)=|A|, so only diagonal assignments resonate
in that coordinate. There is no cross-prime cancellation producing
additional exact zero modes.

This narrows the old D111 resonance warning. Remaining work:
1. bound the exceptional small-q collision product;
2. prove the uniform nonzero additive prime-character estimate under
   the selected CX_DirichletGRH interface;
3. sum its errors over d,e,h,A with the D112 optimal coefficients.

Classification: D113/D114 AX on paper. D95/D100 remains WX.
No Lean source change, no compile request, no evidence promotion.
Lean source delta: +0.


## 37. D116 exact aggregate CRT resonance mass

For squarefree l=∏q and offset set A of size r, define
E_q(A)=Σ_{b mod q}|A∩(b+qZ)|².
D114 gives the exact zero-frequency count R_h for each Fourier
frequency h. Summing by S_h={q:q|h} yields
  Σ_{h mod l} R_h(A,l)
    = ∏_{q|l} ((q-1)E_q(A)+r²).
Subtract h=0:
  Σ_{1≤h<l}R_h(A,l)
    = ∏_{q|l} ((q-1)E_q(A)+r²)-r^(2ω(l)).
The normalized proportion is
  ∏_{q|l} [((q-1)/q)E_q(A)/r² + 1/q] - 1/l.
Every local factor is ≤1. For q>diam(A), E_q(A)=r and
the local factor is (q+r-1)/(qr).

D116 is AX exact finite arithmetic. It aggregates all exact resonances
rather than bounding each frequency separately. It does not yet include
the D113 optimal Selberg coefficients or D97 Fourier weights, and
does not bound the nonzero prime-character sums. Those weighted sums
remain the D100 WX.
No Lean source change, no compile request, no evidence promotion.
Lean source delta: +0.


## 38. D117 multiplicative weighted resonance factorization

For D116's normalized local resonance factor
  F_q(A)=((q-1)E_q(A)+r²)/(q r²),
and nonnegative multiplicative squarefree weights W(l)=∏_{q|l}w_q,
the weighted divisor sum factors exactly:
  Σ_{l|∏P} W(l)(∏_{q|l}F_q(A)-1/l)
    =∏_{q∈P}(1+w_qF_q(A))-∏_{q∈P}(1+w_q/q).

For q>diam(A), F_q(A)=(q+r-1)/(qr), so
F_q(A)-1/q=(r-1)/(qr).

Limitation: D113's actual lcm coefficient
α_l=Σ_{d,e:lcm(d,e)=l}λ_dλ_e for the truncated D112 optimizer
is not known to be multiplicative. A multiplicative majorant for
|α_l| on the exact support must be proved and charged to the error
budget. D117 handles exact zero modes only; nonzero prime sums remain.

D117 is AX exact algebra. Weighted-majorant compatibility and D100
prime-character summation remain WX. No Lean source delta; no build.


## 39. D118 full-Boolean optimizer and lcm coefficient identity

On full squarefree Boolean support, D96 gives λ_d*=μ(d).
For α_l=Σ_{lcm(d,e)=l}λ_d*λ_e*, each q|l contributes the
three membership patterns with signed sum -1. Thus
  α_l=μ(l), and |α_l|=1.
The D117 absolute majorant is exactly W(l)=1, so the complete
zero-resonance sum factors into
  ∏_{q∈P}(1+F_q(A))-∏_{q∈P}(1+1/q).

This removes coefficient growth on full Boolean support. It does not
solve the modulus-range problem: if P contains all primes through u,
the largest modulus is ∏_{q≤u}q=exp(θ(u)), too large for the intended
uniform prime-character estimate. Truncated support controls modulus
size but loses the exact Möbius lcm coefficients.

Candidate next step: full Boolean support on blocks B with
∏_{q∈B}q≤P^(1-δ), plus a rigorously controlled cross-block/tail
decomposition. Naive multiplication of block bounds is not valid.

D118 is AX exact algebra. Block transfer and D100 weighted prime sums
remain WX. No Lean source delta; no compilation request.


## 40. D119-D120: truncated coefficient majorant and Rankin cutoff

D96's valid truncated optimizer bound gives
  |λ_d*|≤∏_{q|d}(1-g_q)^(-1).
For α_l=Σ_{lcm(d,e)=l}λ_d*λ_e*, this yields the exact multiplicative
majorant
  |α_l|≤W_A(l)=∏_{q|l}(1+(1-g_q)^(-1))².
Since d,e≤Z, lcm(d,e)≤Z².

With D116's normalized local resonance factor F_q(A), put
f_q=w_qF_q. For q>2r, g_q≤r/q<1/2, so w_q≤9 and f_q≤9.
For q>max(2r,diam(A)), E_q(A)=r and f_q≤27/(2r).
For q≤2r, the crude finite bound w_q≤(q+1)² holds.

D120 applies Rankin with X=Z² and σ=1+1/log X:
  Σ_{l≤X}∏_{q|l}f_q
   ≤ X^σ∏_{q≤X}(1+f_q/q^σ)
   ≪ X C(r)(log X)^9,
where C(r)=∏_{q≤2r}(1+(q+1)²/q^σ)≤exp(O(r log r)).
This retains the truncated modulus range; it does not extend the
unweighted full Boolean Euler product beyond its useful conductor.

Limitation: D120 controls exact zero-frequency assignment mass only.
It has not incorporated the D97 inverse-sine Fourier multiplier or
the nonzero prime-character sum, nor shown C(r) fits the survivor
margin. D95/D100 remains WX.
D119-D120 are AX finite inequalities / Rankin reduction on paper.
No Lean source delta; no compilation request.


## 41. D122-D123: first-moment zero modes have sparse low conductor

D122 distinguishes the D100 first-moment Fourier expansion from the
D114 second-moment expansion. For the CRT product residue set R_l,
expanding its Fourier transform selects one distinct local residue
per q|l. The p-frequency is zero exactly when q|h*k_q for every q.
The local zero-residue factor is an indicator m_q(A)∈{0,1}, not a
multiplicity ν_q; this uses the residue SET rather than a multiset.

If A⊆{1,...,K}, every q>K has ν_q(A)=r and m_q(A)=0 unless the
selected offset is 0 mod q (impossible for 1≤k≤K<q). Hence all
zero-p-frequency tuples require Q|h, where
Q=∏_{q|l,q>K}q. Writing l=QL, their reduced conductor divides L,
supported only on primes q≤K.

D123 bounds the normalized prefix coefficient sum over h=Qt:
  Σ_{1≤t<L}|c_l(Qt,s)| ≤ C log(2L)/Q.
Since the number of zero-frequency tuples is at most r^ω(l), their
total absolute contribution is
  ≤ C r^ω(l) log(2L)/Q.
The refined expression retains the exact local factors ν_q(A) and
the zero-residue indicators m_q(A).

This is an AX finite bound. Its sum over l,A with D112 optimal
coefficients still requires collision-sensitive control; nonzero
p-frequencies still require the uniform prime-character estimate.
D95/D100 remains WX.
No Lean source delta; no precompile request.


## 42. D124-D125: collision-sensitive average of first-moment zero modes

For A⊂[1,K], |A|=r≤K, let E_A be the primes q≤K dividing
at least one offset k∈A. In D124, the exceptional divisor
d=∏_{q|L,q∤t}q must divide the product of offsets, so d|∏_{k∈A}k
and d is supported on E_A. The exact prefix coefficient summation
gives
  Σ_t R_{Qt}^{(1)}|c_l(Qt,s)|
   ≤ C r^ω(Q)/Q * log(2K^r)
      * ∏_{q∈E_A∩L}(1+r/q)
      * ∏_{q∈L\\E_A}(r/q).

D125 averages the exceptional-prime product over uniform r-subsets
A⊂[1,K], assuming K≥2r². For q≤r, the product
∏(1+r/q) is deterministically exp(O(r)). For q>r, expand it over
squarefree S. Assign each q|S to one of r offsets; for a fixed
assignment the probability of all divisibilities is at most 2/S
because (K)_r≥K^r/2. There are at most r^ω(S) assignments, so
P(S⊂E_A)≤2r^ω(S)/S. Consequently
  E_A ∏_{r<q≤K}(1+(r/q)1_{q∈E_A})
   ≤2∏_{r<q≤K}(1+r²/q²)
   ≤exp(O(r)).
The complementary product ∏_{q∈L\\E_A}(r/q) is also ≤exp(O(r)).
Therefore
  E_A[Σ_t R_{Qt}^{(1)}|c_l(Qt,s)|]
    ≤exp(O(r)) log(2K^r),
uniformly in l,s, with additional factor r^ω(Q)/Q retained.

D125 is AX on paper for the unweighted uniform offset-subset average.
The D112 optimizer and D90 moment weights depend on A through ν_q(A);
their weighted average is not yet controlled. Summation over l and
the nonzero prime-character part remain WX. No Lean source change.


## 43. D126-D127: weighted zero modes and reduced-conductor prime sums

D126 replaces the A-dependent D119 coefficient majorant by a uniform
one. For r=|A|:
  b_q(r)=q if q≤r, and q/(q-r) if q>r,
gives |λ_d*(A)|≤∏_{q|d}b_q(r), hence
  |α_l(A)|≤W_r(l)=∏_{q|l}(1+b_q(r))².
The Rankin Euler product is bounded by
  Σ_{l≤X}W_r(l)≪X exp(O(r))(log(2X))^9.
Combining with D125 gives the D112-weighted exact zero-mode average
  ≪ X exp(O(r))(log(2X))^9 log(2K^r),
before the outer p-block and moment normalization.

D127: on U_m, expand an additive character in multiplicative
characters. Parseval gives Σχ|cχ|²=1. Cauchy and Dirichlet GRH then
give
  |Σ_{P<p≤2P}e_m(ap)|
    ≪sqrt(P φ(m))log²(2mP)+ω(m)
for (a,m)=1. For a nonzero frequency t mod l, reduce to
m=l/gcd(t,l), so imprimitive frequencies use their true conductor.

D127 is conditional on CX_DirichletGRH. It is a per-frequency bound,
not the complete weighted D100 sum. The crude r^ω(l) assignment
count remains too costly; use D110/D111 joint offset moments.
D95/D100 remains WX. No Lean source delta or compile request.


## 44. D128 correction: additive prime sums have a Ramanujan main term

Correction to the previous D127 summary: the pure square-root bound
for an additive prime sum is false because the principal multiplicative
character has coefficient μ(m)/φ(m) for squarefree m and (a,m)=1.

The exact decomposition is
  Σ_{P<p≤2P}e_m(ap)
   = μ(m)/φ(m) * #{P<p≤2P:p∤m}
     + O(√(Pφ(m))log²(2mP)+ω(m)),
conditional on CX_DirichletGRH for the nonprincipal characters.
For frequency t mod squarefree l, use reduced conductor
m=l/gcd(t,l), a=t/gcd(t,l).

Thus D100 has three pieces:
1. exact zero additive p-frequency (D122-D126);
2. Ramanujan principal main term μ(m)/φ(m), requiring signed
   aggregate summation;
3. nonprincipal GRH error with the reduced conductor.

The principal contribution cannot be discarded or absorbed into the
GRH error. D95/D100 remains WX. No Lean source delta or compilation.


## 45. D129: exact unit mean of the Ramanujan principal projection

For R⊂{0,…,l−1}, |R|=ρ, and U_l the reduced residues,
define Δ_R(s)=|R∩[0,s)|−sρ/l and
A_l(r)=#{s∈U_l:s≤r}. Then
  (1/φ(l))Σ_{s∈U_l}Δ_R(s)
   =ρ/2−(1/φ(l))Σ_{r∈R}A_l(r)
   =(1/φ(l))Σ_{r∈R}(φ(l)/2−A_l(r)).
This is exactly the principal multiplicative-character projection
of the additive Fourier expansion. Its absolute value is at most ρ/2,
which is generally too large.

In the actual D113 receiver, R_l depends on p through the translated
local sets {a_q−kp}; therefore the fixed-set unit-mean formula cannot
be applied until the p-dependent phases/assignments are reassembled.
A signed aggregate cancellation or structural rank-discrepancy bound
for these moving CRT product sets is still required.

D129 is AX exact finite identity. The principal projection's useful
uniform bound remains WX; nonprincipal GRH error still needs complete
weighted summation. No Lean source delta or compile request.


## 46. D133-D136: principal mean and nonprincipal L2 reduction

D133 returns to the actual moving CRT tuple. For a tuple K mod l
with gcd(K,l)=g and L=l/g, averaging p uniformly over U_l reduces
to counting reduced residues in t consecutive integers modulo L.
Inclusion-exclusion gives the uniform discrepancy
  |mean_{p∈U_l}1_{a-pK mod l<s}-s/l|
    ≤2*2^ω(L)/φ(L)
    =2∏_{q|L}2/(q-1).
Summing over local residue tuples yields
  |PrincipalMean_l(A,a,s)|
    ≤2∏_{q|l}[m_q+(ν_q-m_q)2/(q-1)],
where m_q=1_{0∈A mod q}. This is uniform in arbitrary labels and s.

D134 averages that local product over uniform r-subsets A⊂[1,K].
For q≤2r, the product is deterministically exp(O(r)). For q>2r,
the local factor is ≤1 unless q divides a selected offset, in which
case it is ≤1+2r/(q-1). The D125 assignment probability then gives
  E_A ∏_{q|l}F_q(A)≤exp(O(r)).
Combining with D126's A-independent optimizer majorant and Rankin:
  E_A Σ_{l≤X}|α_l(A)|*|PrincipalMean_l|
    ≤ C X exp(O(r))(log(2X))^9.
This closes the weighted principal-character aggregate at the
pre-outer-normalization level.

D135: For the combined CRT tuple function on U_l, multiplicative
character Parseval gives the exact L2 coefficient mass
  Σχ|c_{h,χ}|²=∏_{q|l}V_q(h,A),
  V_q=ν_q² if q|h, and ν_q(q-ν_q)/(q-1) otherwise.
Under CX_DirichletGRH, Cauchy gives the per-frequency nonprincipal
prime sum bound
  ≪√(Pφ(l))log²(2Pl)*∏q√V_q.
Summing prefix frequencies by gcd strata gives the local divisor
factor
  H_l(A)=∏_{q|l}[ν_q/q+√(ν_q(q-ν_q)/(q-1))]
         -∏_{q|l}ν_q/q.

D136 applies Rankin to W_r(l)H_l(A), obtaining
  Σ_{l≤X}W_r(l)H_l(A)
    ≪X exp(O(r))(log(2X))^(C√r).
But after the individual-modulus GRH conductor factor and summing
absolute values over l, the bound is only
  ≪√P X^(3/2) exp(O(r))
      (log(2PX))²(log(2X))^(C√r+1).
At the natural X≈P scale this is not small enough. The bottleneck
has moved from local assignment counting to the conductor factor
and absolute modulus summation.

Conclusion: the principal character aggregate is controlled before
outer normalization. The nonprincipal part needs a mean-value
large sieve over moduli/frequencies or a short-modulus/large-prime
decomposition. D95/D100 remains WX.


## 47. D137-D138: coherent multiplicative-character recombination

Instead of applying character expansion separately for each additive
frequency h and summing absolute values, define the single moving
fiber-count function
  G(u)=#{k∈K_l(A): a-u*k mod l ∈ [0,s)}
on U_l, where K_l(A) is the CRT product of the distinct local
offset-residue sets.

Fourier inversion gives
  G(u)=Σ_h c_l(h,s)e_l(-ha)Σ_{k∈K_l(A)}e_l(huk).
Expand G once in multiplicative characters:
  G(u)=Σχ Cχχ(u).
Then C_{χ0}=E_u G(u), which is the D133-D134 principal mean, and
  Σ_{χ≠χ0}|Cχ|²=Var_{u∈U_l}(G(u)).
This retains all h-cancellation before the GRH estimate.

D138 expands the variance exactly into pair incidences:
  E_u G(u)²
   =Σ_{k,k'∈K_l(A)}
      P_u(a-uk∈[0,s), a-uk'∈[0,s)).
The pair pattern is stratified by g=gcd(k-k',l), with exact
multiplicity
  ∏_{q|g}ν_q(A) * ∏_{q|l/g}ν_q(A)(ν_q(A)-1).
The difference coordinate u(k-k') is uniform on its reduced-residue
orbit, but the common absolute-position condition remains global.
No local independence is asserted.

This replaces D135's h-wise triangle inequality by one variance
problem. A uniform interval-pair incidence bound for Var(G), followed
by a mean-value large sieve over moduli, is now the preferred route.
D95/D100 remains WX.


## 48. D139: exact CRT-local pair-orbit kernel

For two CRT offset tuples k,k' and label a, each q-coordinate of
(a-uk,a-uk') as u ranges over F_q^× is
(a_q-u_q x_q,a_q-u_q y_q), x_q=k mod q, y_q=k' mod q.
Its exact local multiplicity J_q(v,w) is:
- x=y=0: q−1 at (a_q,a_q), zero elsewhere;
- x=0,y≠0: one on v=a_q,w≠a_q;
- x≠0,y=0: one on w=a_q,v≠a_q;
- x,y≠0: one on the affine line
  w−a_q=(y/x)(v−a_q), excluding (a_q,a_q).

Therefore
  P_u(a-uk∈I_s,a-uk'∈I_s)
   =φ(l)^(-1)Σ_{v,w∈I_s mod l}∏_{q|l}J_q(v,w).
This is an exact CRT-local orbit formula. The global interval square
is the only nonfactorized condition. The gcd stratum q|k−k' is the
slope-one diagonal orbit when the common residue is nonzero; the
zero/zero case has multiplicity q−1 and must be kept separate.

D139 is AX exact. The remaining analytic task is a uniform count of
points in I_s×I_s on these CRT products of affine lines, over all
local slopes and labels. This is the concrete variance/large-sieve
receiver for D137-D138.


## 49. D140: PAP-687 as coupled short-interval sieve inequality

For each large prime z<p≤x, let r_p be a(p) mod p in [0,p).
The hit n∈[1,B], n≡r_p mod p, is uniquely n=r_p+pm with
m in the consecutive interval I_p={m:1≤r_p+pm≤B}.
For q≤z, p is invertible mod q and the original small-prime
avoidance condition becomes
  m≠b_q^(p) mod q,
  b_q^(p)=(a(q)-r_p)p^(-1) mod q.
Thus exactly
  |{n∈S_{x,a}:n≡a(p) mod p}|=S_z(I_p,b^(p)),
and |S_{x,a}|=S_z([1,B],a).
PAP-687 is precisely
  Σ_{z<p≤x}S_z(I_p,b^(p))<S_z([1,B],a).

The transformed shifts b_q^(p) are coupled across p through the
same original labels a(q),a(p); they cannot be treated as independent
random residue systems. The interval length is about B/p, as short
as O(log²x(loglog x)^C) for p near x. Uniform pointwise sieve
density estimates on these short intervals are therefore unavailable
without exploiting this coupling.

Scale calculation: for z=x^θ and B≈x log²x(loglog x)^C,
the expected large-prime main-term ratio is Σ_{z<p≤x}1/p→log(1/θ).
It is <1 when θ>e^(−1). The initial lower-bound linear-sieve
parameter tends to 1/θ, and its dimension-one lower function is
positive for 1/θ>2, suggesting θ<1/2. Hence e^(−1)<θ<1/2 is a
nonempty candidate scale window. This is not a proof of the required
uniform coupled short-interval inequality.

D140 is AX exact reindexing plus scale compatibility. The coupled
short-interval sieve estimate is still PAP-687/WX.
No Lean source delta; no precompile request.


## 50. D141: PAP as maximal residue discrepancy on the initial sifted set

For S=S_{x,a}, N=|S|, define
  M_p(b)=#{n∈S:n≡b mod p},
  D_p=max_b|M_p(b)-N/p|,
  H=Σ_{z<p≤x}1/p.
Then
  Σ_{z<p≤x}M_p(a(p))≤HN+Σ_pD_p.
So PAP follows from Σ_pD_p<(1-H)N.

With F(α)=Σ_{n∈S}e(αn), exact orthogonality and Cauchy give
  D_p≤p^(−1/2)(Σ_{1≤h<p}|F(h/p)|²)^(1/2),
and hence
  Σ_pD_p≤√H(Σ_pΣ_{h=1}^{p−1}|F(h/p)|²)^(1/2).
The fractions h/p are distinct and x^(−2)-separated. The generic
additive large sieve gives
  Σ_pΣ_h|F(h/p)|²≤(B+x²)N.
Thus the sufficient criterion is
  H(B+x²)<(1-H)²N.

At z=x^θ, H→log(1/θ). The main-term margin is positive for
θ>e^(−1), consistent with D141's D140 scale window. But for
B≈x log²x and N≈x log x, the generic large-sieve error is
≈x√N, too large by about √(x/log x). It does not prove PAP.

The missing improvement must exploit that S is itself sifted by
adversarial small-prime residue classes. A sifted-set large sieve
uniform in those labels is the exact remaining WX. D141 adds no
new endpoint.
Lean source delta: +0. No precompile request.


## 10. Named frozen alias — FROZEN_ERDOS_MIN

B-Tier attachment: Erdos687Jacobs/FROZEN_ERDOS_MIN_B-TIER.txt

FROZEN_ERDOS_MIN is an exact named alias of the frozen PAP-687 strict occupancy inequality. It is not a new or stronger theorem and does not change the quantifiers, interval, residue assignments, cutoff convention, or selected parent growth bound.

The alias register indexes the project's exact identities and candidate providers: D140/D141/D145, D10/D11/D14/D16, D17/D19/D20/D22-D25/D34-D42, D43-D62, D406-D412, and D413-D436. It also records the withdrawn/corrected claims so they cannot be reused as proof steps.

Active primitive WX count remains 1: the uniform strict occupancy inequality. No BX or Lean evidence promotion occurred.


## 11. FROZEN_ERDOS_MIN — native pre-Lean alias

Prepared module: Erdos687Jacobs.Spine.FrozenErdosMin
Source: Erdos687Jacobs/Spine/FrozenErdosMin.lean

The module defines FROZEN_ERDOS_MIN as an abbreviation of the existing
Spine.PAP687 carrier and exposes the exact equivalence, occupancy-budget
projection, and conditional downstream closure. The package root imports
the module. No second structure or additional arithmetic assumption is
introduced.

Static inspection only; no Lean execution or worker request. Native
compilation remains UNKNOWN. The primitive strict occupancy budget
remains WX; no BX or A-Tierability promotion.


## 12. Centered-discrepancy pre-Lean interface

Prepared modules:
- `Erdos687Jacobs.Spine.FrozenErdosMinCentered`
- `Erdos687Jacobs.Spine.FrozenErdosMin`

The first defines H_x, N_x, M_p, δ_p=M_p−N_x/p and the exact
centered discrepancy. It prepares the finite equivalence
  Σ_p M_p<N_x iff Σ_p δ_p<(1−H_x)N_x,
plus a constructor from a proved uniform centered estimate to the
existing PAP687 carrier. The second exposes these under the named
FROZEN_ERDOS_MIN interface. The package root imports the alias.

This is exact algebraic pre-Lean preparation only. The centered
inequality is not estimated; compilation is UNKNOWN; no worker
request or evidence promotion. The primitive WX remains one.


## 13. Maximal-deviation pre-Lean bridge

Prepared module: `Erdos687Jacobs.Spine.FrozenErdosMinMaximal`.
It accepts a one-sided envelope for each selected prime deviation,
sums those bounds into the centered discrepancy, and maps a strict
aggregate envelope margin to the existing PAP687 carrier. This is
the exact finite receiver for a D141-style provider. It does not
supply the arithmetic pointwise or aggregate estimates. Package root
imports the module. Source-only; no compilation or worker request.


## 14. Incidence-to-adjoint Gram pre-Lean attachment

Prepared module: `Erdos687Jacobs.Spine.FrozenErdosMinAdjoint`.
It identifies the selected centered-discrepancy pairing with the sum
of the sparse adjoint vector and rewrites its counting-measure L2 energy
as the existing prime-pair Gram. The operator norm estimate and
constant-vector pairing bound remain unproved analytic interfaces.
The package root imports the module. Source-only; no worker request,
compilation, or evidence promotion.


## 15. Finite constant-vector Cauchy receiver

Prepared module `Erdos687Jacobs.Spine.FrozenErdosMinCauchy` proves the
finite Cauchy–Schwarz estimate for the constant-vector pairing and
adjoint counting-measure L2 energy. The arithmetic real-part identity
and strict adjoint-energy estimate remain open provider interfaces.
The package root imports the module. This module postdates the prior
Leaner-03 frozen source request and has not been submitted for native
compilation.


## 16. Real-part occupancy pairing and strict Cauchy receiver

Prepared module `Erdos687Jacobs.Spine.FrozenErdosMinRealPairing` fixes the
selector coefficients to one and identifies the real part of the sparse
adjoint pairing with the sum of real prime deviations. The finite Cauchy
bridge then converts a strict L2 adjoint-energy estimate into the exact
strict centered margin, provided N is the finite population cardinality.
The remaining attachments are the arithmetic indicator/cardinality
specialization and the strict Gram-energy estimate. Source-only; not
included in the previous Leaner-03 request.
