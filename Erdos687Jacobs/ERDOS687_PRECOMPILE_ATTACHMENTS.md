# Erdős 687 — native operator precompile and attachment register

Branch: main  
Target: D12 / large-prime multi-occupancy  
Mode: pre-Lean + precompile planning  
Worker cache target: Leaner-01  
Toolchain target: Lean 4.33.0  
No CI request submitted in this pass.

## 1. Purpose

Precompile means compiling already-existing project-native operator modules on the authorized Leaner worker so their compatible .olean artifacts can be reused when the final D12 receiver is ready. This is separate from proving D12 and separate from compiling the Erdős conditional wrapper again.

Do not count a precompiled operator as an Erdős proof. The operator must be attached through an explicit Lean import and its hypotheses must be discharged.

## 2. Priority attachment: finite square-sieve operators

Source package: attack-on-collatz  
Native source: AttackOnCollatz/FiniteSquareSieve.lean  
Source blob: 69aa85ba88f4e673de985b920fdc259c21babe7a

Exact existing declarations:
- AttackOnCollatz.sieveRowCount
- AttackOnCollatz.finiteSieveEnergy
- AttackOnCollatz.finiteSieveSquareSum
- AttackOnCollatz.finiteSieveSquareSum_eq_rows
- AttackOnCollatz.finiteSieveSquareSum_le_energy
- AttackOnCollatz.largePrime_card_le_squareSum
- AttackOnCollatz.oddSquarefreeWeight_l1_le

Required source chain:
- FiniteSquareSieve.lean imports AttackOnCollatz.FiniteReindex
- FiniteReindex.lean imports AttackOnCollatz.Inputs
- Inputs.lean imports AttackOnCollatz.Definitions
- Definitions.lean imports Mathlib

Relevance to D84/D90:
- Exact quadratic expansion into divisor-pair rows.
- LCM-indexed energy kernel.
- Positive square majorant for large-prime survivors.
- Explicit L1 error budget.

Transfer gap:
The source indicators are d ∣ n, not translated residue indicators n ≡ a_q (mod q). D90 needs a residue-class version of sieveRowCount and a compatible LCM/CRT row estimate. Do not treat the current divisibility operator as already proving the translated-residue estimate.

## 3. Secondary attachment: moving-prime frame

Source package: FRONTIER_WITNESS  
Native module: FRONTIER_WITNESS/Spine/Moving.lean  
Supporting modules: Supply, Perturbation, Geometry  
Source blob: c5334af4a634935fbe356984091058e92914817e

Exact declarations:
- FrontierWitness.MovingFrame
- FrontierWitness.moving_of_cells
- FrontierWitness.Cell.cellSupply_of_sieve
- FrontierWitness.frame
- FrontierWitness.gram_error
- FrontierWitness.gram_error_linear

Relevance:
- Moving prime-root selection in logarithmic cells.
- Quantitative Gram/frame stability.
- Candidate source for the D67 side branch and structured prime subfamilies.

Transfer gap:
The theorem supplies special prime roots and requires CellSiegelWalfisz plus CellPairSieve. It does not bound arbitrary labels a_p on all large primes and does not close D82/D90. This is a side-branch operator, not the primary D12 provider.

## 4. Tertiary attachment: RR/M40 progression moments

Source package: rh-red/weakpnt  
Native module: RHRedWeakPNT/M40/Resolvent.lean  
Namespace: GPArithmetic.M40.RR  
Source blob: 8b2fac1e3463e50d6fc7236cac1dec97833ca11a

Potential reusable declarations:
- GPArithmetic.M40.RR.poisson
- GPArithmetic.M40.RR.sample
- GPArithmetic.M40.RR.wave
- GPArithmetic.M40.RR.moment_wave
- GPArithmetic.M40.RR.moment_spectrum
- GPArithmetic.M40.RR.spectrum_continuous

Relevance:
- Integrated, smoothed prime-progression supply under the explicit RR/GRH hypotheses in the associated analytic spine.

Transfer gap:
- This is not a short-interval arbitrary-residue occupancy theorem.
- Its package has a large transitive dependency graph: RHRed, KTheta6N, RemoteAHVR/AHVR/HVR packages.
- Do not attach this package merely to get a prime-counting bound that does not act on the survivor set.

## 5. Toolchain and dependency compatibility audit

Observed toolchains:
- Erdos687Jacobs: leanprover/lean4:v4.33.0
- attack-on-collatz: leanprover/lean4:v4.33.0
- FRONTIER_WITNESS: leanprover/lean4:v4.33.0
- rh-red/weakpnt: leanprover/lean4:v4.33.0

Dependency identity is not yet unified:
- Erdos687Jacobs/lakefile.lean requires upstream mathlib4 at db584cd6d46c92f209a44c0f1c829460d327499d.
- attack-on-collatz and FRONTIER_WITNESS require the repository-local NativeMathlib433 path package.
- The inspected Mathlib/Data/Finset/Powerset.lean source blob is identical in NativeMathlib433 and the upstream mathlib revision, but one file match is not a complete cache-compatibility certificate.
- AttackOnCollatz also declares path dependencies on LanglandsAssembly, CollatzFrontierSuperCandidate, and CollatzFrontierAZeroDensity.
- FRONTIER_WITNESS depends on AttackOnPrimes, which itself depends on NativeMathlib433.
- rh-red/weakpnt has the heaviest transitive package graph.

Consequently, do not add AttackOnCollatz or FRONTIER_WITNESS to the Erdős Lake graph until the Mathlib package identity and all transitive path dependencies are resolved. Avoid two simultaneous packages exporting the Mathlib module root.

## 6. Precompile batch design

Preferred order, subject to dependency unification:

1. Batch A — square-sieve donor: compile only the required native module closure for AttackOnCollatz.FiniteSquareSieve on Leaner-01. Preserve compiled imports on E. Do not build unrelated Collatz endpoints if the scheduler supports a module-scoped target.
2. Batch B — moving-frame donor: compile FRONTIER_WITNESS.Spine.Moving and its actual import closure only if D67 is still needed as a side branch.
3. Batch C — RR/M40: defer. Its dependency graph is disproportionately large and it does not directly discharge D90.

If the CI scheduler only accepts whole-package +Package:leanArts targets, Batch A must be cost-assessed against the full AttackOnCollatz package before submission. Do not silently substitute a whole-package build for a module-scoped precompile.

## 7. D90 receiver to be built after precompile

The intended new receiver is a translated-residue square energy:

- residueSieveRowCount S d e a: count of points satisfying the combined translated residue constraints.
- finiteResidueSieveSquareSum: square of the weighted translated-residue majorant over the actual survivor interval.
- finiteResidueSieveSquareSum_eq_rows: exact pair expansion.
- finiteResidueSieveSquareSum_le_energy: error bound using an averaged CRT row remainder, not the old crude full L1-square bound.
- A final high-moment/fiber receiver tied to D88–D90.

The existing finiteSieveSquareSum_eq_rows is the algebraic template. The translated residue row estimate and improved weighted error are still the mathematical WX; precompilation alone does not close them.

## 8. Current status and guardrails

- D16 and the explicit D12 conditional closure are already native Lean PASS in Erdős package run 51702680479.
- D84/D87/D88 exact source plans are pre-Lean only.
- D82/D90 large-prime multi-occupancy remains the single active WX.
- No new Lean module, Lake dependency, or package-root import was changed in this pass.
- No local Lean/Lake/kernel execution.
- No CI precompile request submitted yet: package/cache compatibility must be resolved first.
- Do not signal conditional-formal-closure again; it is already recorded for the explicit D12 wrapper.
- Do not promote D82/D90 until a complete on-paper arithmetic estimate is derived.


## 9. Isolated square-sieve precompile harness prepared

New workspace:
  Erdos687Jacobs/precompile-square-sieve/

Files:
  lakefile.toml
  lean-toolchain
  README.md

Lake root:
  AttackOnCollatz.FiniteSquareSieve
Source directory:
  ../../attack-on-collatz
Dependency:
  NativeMathlib433 at ../../LeanCutout/NativeMathlib/Mathlib433
Toolchain:
  Lean 4.33.0
Intended target:
  +Erdos687SquareSieveCache:leanArts

This isolates the exact donor import closure:
  FiniteSquareSieve -> FiniteReindex -> Inputs -> Definitions -> Mathlib
without adding AttackOnCollatz or its unrelated package dependencies to
the Erdős target. The target root and path were read back from main.

Execution status:
  PRECOMPILE WORKSPACE PREPARED.
  No native compilation executed.
  No precompile request submitted.
  No .olean cache artifact or worker receipt exists.

Provider obstruction at the currently adopted/read pin
workflows-paradise 286f544daf68c3dbb0aba5f3493f105d92157d78:
  CURRENT_STATE says PENDING_WSL_IMPLEMENTATION and
  NOT_VERIFIED; GPT spec says production runtime unimplemented and
  Lean/Lake/kernel audits blocked pending separately authorized,
  independently verified native E integration.
  GitHub Actions is scheduling/status only, not a Lean compiler.
  No authenticated native compiler endpoint is available through the
  current tool session. Therefore no honest ! precompile or !!
  running-attempt signal can be emitted.

Next prerequisite:
  obtain the registered native E worker integration/authorization or
  the exact authenticated endpoint and assignment schema. Then submit
  this isolated workspace to Leaner-01 and retain the result on E.
  Do not dispatch a normal GitHub-hosted Lean job or claim precompile.


## 10. Exact D90 transfer analysis for the square-sieve donor

The donor operator is structurally relevant, but the transfer is not a direct import-and-relabel.

For a fixed p and fixed r-set A of k-offsets in D88, define the forbidden residue set in the transposed variable a:
  R_q(A) = {a_q - k*p mod q : k in A}.
Its cardinality is nu_q(A) <= r, and equals r when q exceeds the diameter of A.

Define the integer-valued polynomial product
  F_{p,A}(a) = product_{q<=u prime} product_{b in R_q(A)} (a-b),
using integer representatives b. Then:
  q | F_{p,A}(a) iff a mod q lies in R_q(A).
Thus an admissible a (one for which all a+kp survive the q-sieve for k in A) satisfies
  q does not divide F_{p,A}(a) for every q<=u.
For squarefree d supported on q<=u, admissibility implies d does not divide F_{p,A}(a) unless d=1. This is the exact large-prime square-sieve analogue of the donor's largePrime_card_le_squareSum.

However, the pair-row operator changes:
  RCount(A0,d,e) =
    #{a in A0 : d | F_{p,A}(a) and e | F_{p,A}(a)}.
Equivalently lcm(d,e) | F_{p,A}(a). For each q dividing lcm(d,e), the allowed a-residues are R_q(A), with nu_q(A) choices. CRT gives
  rho_{p,A}(l) = product_{q|l} nu_q(A)
  residue classes modulo l=lcm(d,e).
Therefore the interval row estimate is
  |RCount - |A0|*rho(l)/l| <= rho(l),
not <=1 in general. For fixed A with r offsets, rho(l) can be as large as r^omega(l).

This is the precise transfer obstruction: the existing finiteSieveSquareSum_le_energy assumes row error <=1. It cannot be reused unchanged for the D88 high-moment receiver. A valid attachment needs either:
1. a weighted row-error theorem with error rho(l), plus a proof that the resulting weighted double sum is below the survivor budget; or
2. a modified Selberg weight supported on a level D for which the r^omega(l) error sum is controlled; or
3. a direct multi-residue square-sieve operator whose coefficients absorb rho(l).

The donor's exact pair expansion finiteSieveSquareSum_eq_rows is reusable verbatim after replacing the row predicate by lcm(d,e) | F_{p,A}(a). The majorant lemma is reusable only after the row-error upgrade is proved.

## 11. Precompile decision refined

Precompile only the existing donor modules:
  AttackOnCollatz.FiniteReindex
  AttackOnCollatz.FiniteSquareSieve
and their Mathlib import closure.

Do not precompile a speculative translated-residue module before its row-error theorem exists. Do not import the full AttackOnCollatz package into Erdos687Jacobs.

The isolated harness remains:
  Erdos687Jacobs/precompile-square-sieve/
  target +Erdos687SquareSieveCache:leanArts

This is still a cache-producer candidate, not an executed build. The provider pin's runtime remains specified as unimplemented/unverified, so no ! signal and no !! signal are warranted.


## 12. D91 — exact polynomial-value square-sieve adapter, including multiplicity

The translated-residue polynomial can be made a literal input to the donor's divisibility square-sieve only after preserving the parameter a as an index, not by taking a Finset image (which can collapse repeated values).

For fixed p and offset set A, choose integer representatives b_{q,k} in [0,q) for a_q-kp mod q and define
  F(a)=product_{q<=u prime} product_{k in A} (a-b_{q,k}),
with duplicate factors retained. Then for every prime q<=u:
  q | F(a) iff a mod q belongs to R_q(A).
This equivalence is exact, including duplicate residues.

For an admissible a, q does not divide F(a) for every q<=u. Hence no squarefree d>1 supported on primes <=u divides |F(a)|. Define
  N_a = NatAbs(F(a))  (or Int.natAbs after casting the polynomial to ℤ).
The donor's pointwise majorant applies to N_a provided F(a)≠0; admissibility implies this because if F(a)=0 then every prime factor q divides F(a), contradicting q∤F(a) for any q<=u. For u>=2 there is at least one such q.

The correct finite square sum is a parameter-indexed sum:
  Sum_{0<=a<p} (sum_{d in D, d|N_a} w_d)^2.
Do not define A := (Finset.range p).image N; that loses multiplicity when N_a=N_a' for distinct a,a'.

For squarefree d,e supported on q<=u, l=lcm(d,e), the row condition l|N_a is equivalent to, for every q|l, a lying in one of nu_q(A) residue classes modulo q. CRT gives exactly
  rho_A(l)=product_{q|l} nu_q(A)
  distinct classes modulo l.
Thus for the interval a∈[0,p):
  | #{a<p:l|N_a} - p*rho_A(l)/l | <= rho_A(l).
This is the precise translated-residue row estimate.

## 13. D92 — weighted rho-error requirement and current donor failure

Applying the donor expansion gives a main term
  p * sum_{d,e in D} w_d*w_e*rho_A(lcm(d,e))/lcm(d,e)
and an absolute row-error at most
  E_rho(D,A)=sum_{d,e in D}|w_d*w_e|*rho_A(lcm(d,e)).

Since nu_q(A)<=r, multiplicativity gives
  rho_A(lcm(d,e)) <= r^omega(lcm(d,e))
                    <= r^omega(d)*r^omega(e).
Consequently
  E_rho(D,A) <= (sum_{d in D}|w_d| r^omega(d))^2.

This is exact but the existing donor bound only provides
  sum_d |w_d| <= u^2
and pointwise |w_d|<=d. It does not bound the r^omega-weighted L1 norm at the scale required by D90. The crude estimate
  sum_{d<=D, squarefree}|w_d| r^omega(d)
    <= sum_{d<=D} d*r^omega(d)
is too large for the available survivor margin for the intended growing r.

Therefore finiteSieveSquareSum_le_energy cannot be reused by simply replacing its row estimate with rho(l). The needed new native operator is:
  finiteResidueSquareSum_le_weightedEnergy
with an explicit bound for the weighted rho-error, preferably using weights optimized for the multiplicity profile nu_q(A), not the generic odd-squarefree weights.

## 14. D93 — multiplicity-adapted Selberg weight target

The natural local dimension is nu_q(A), not the worst-case r at every prime. Define
  g_A(q)=nu_q(A)/q
and extend multiplicatively to squarefree d:
  g_A(d)=product_{q|d}g_A(q).
The main quadratic form becomes
  Q_A(w)=sum_{d,e} w_d*w_e*g_A(lcm(d,e)).
A Selberg optimization should choose coefficients with the constraint w_1=1 and minimize Q_A(w), while controlling
  R_A(w)=sum_{d,e}|w_d*w_e|*rho_A(lcm(d,e)).
The standard one-dimensional Selberg weights in the donor optimize the special case nu_q(A)=1. They are not automatically optimal for the variable-dimensional profile nu_q(A).

A viable D90 closure would require a uniform pair of estimates, for every p and every offset set A of size r:
  Q_A(w_A) <= Main_A(p,r)
  R_A(w_A) <= Error_A(p,r),
with the total over p and the moment conversion from D88 fitting below the survivor margin. No such optimized weight or aggregate bound is currently derived.

## 15. Precompile decision: donor source remains useful, but cache is not closure

The exact reusable declarations remain:
- finiteSieveSquareSum_eq_rows: algebraic template.
- finiteSieveSquareSum_le_energy: template only; current row-error premise is too strong for D92.
- largePrime_card_le_squareSum: pointwise positivity template, reusable after indexing over a rather than a set image.
- finiteSieveEnergy: template for the new multiplicity kernel Q_A.
- sieveRowCount: must be replaced by the polynomial-value row count with multiplicity.

The isolated cache producer still targets only AttackOnCollatz.FiniteReindex and AttackOnCollatz.FiniteSquareSieve. The translated-residue receiver is not yet ready to compile.

No local Lean/Lake/kernel execution. No CI request submitted. No cache artifact exists. The provider pin remains runtime-unimplemented/unverified, so neither ! nor !! is warranted.


## 16. CORRECTION to D91: no scalar polynomial encoding

The proposed scalar product
  F(a)=product_{q<=u} product_{k in A}(a-b_{q,k})
does NOT satisfy
  q|F(a) iff a mod q lies in R_q(A),
because a factor belonging to a different prime q' can also be divisible by q. This invalidates the claimed scalar-integer input to largePrime_card_le_squareSum. Withdraw that direct adapter.

The correct exact object is the family of local polynomials
  F_q(a)=product_{k in A}(a-b_{q,k}),
with
  q|F_q(a) iff a mod q lies in R_q(A).
Admissibility is the vector of conditions q∤F_q(a), one for each q≤u. It is not equivalent to avoiding small prime divisors of one scalar product.

Therefore the donor must be generalized from one integer divisibility predicate d|n to a vector/local predicate:
  LocalAvoid(a,d) := for every q|d, q∤F_q(a),
or, for the complementary square-sieve majorant,
  LocalHit(a,d) := for every q|d, q|F_q(a).
The row count is then a CRT count with rho_A(d)=product_{q|d}nu_q(A), and the main density rho_A(d)/d. The pair expansion remains algebraically available for any chosen local weights, but the donor's pointwise large-prime majorant must be reproved for LocalAvoid; it is not inherited from the scalar integer lemma.

D92's rho-error calculation remains valid for this local predicate:
  |#{a<p: LocalHit(a,l)} - p*rho_A(l)/l| <= rho_A(l).
The weighted error remains E_rho=sum_{d,e}|w_d w_e|rho_A(lcm(d,e)).
D93 remains the correct optimization target, now explicitly a multi-modulus Selberg/square-sieve operator rather than an integer-valued polynomial square sieve.

This correction preserves the useful CRT row analysis but removes the invalid scalar reduction. No proof or evidence promotion is claimed.


## 17. D94 — exact native CRT row operator for arbitrary residue families

New donor discovery: AttackOnCollatz.SieveCRT is a better precompile root than FiniteSquareSieve alone.

Reusable declarations:
- intervalResidue
- intervalResidue_card_bounds
- intervalResidue_error_le_one
- dyadic_coprime_lcm
- dyadicSieveRow_error
- native_dyadicClassCount_le_square_budget

The key generic operator is intervalResidue_error_le_one(X,M,s): every single residue class modulo M in [1,X] has count X/M with absolute error at most 1.

D90 requires a set R of rho distinct residues modulo M=lcm(d,e), not one residue. Define
  intervalResidueFamily(X,M,R)
    = {n in [1,X] : n mod M ∈ R}.
The residue classes are pairwise disjoint, so summing the one-class estimate gives the exact bound
  |card(intervalResidueFamily) - X*rho/M| <= rho.
This is precisely the D92 row error. In the D88 transpose, CRT gives
  rho = product_{q|M} nu_q(A),
with nu_q(A) the number of distinct translated forbidden residues.

Therefore the donor already supplies the hard interval-counting primitive. The remaining extension is finite disjoint-union bookkeeping over the CRT residue family, plus the weighted Selberg error sum. This is materially smaller than rebuilding the CRT row theorem from scratch.

New precompile root:
  AttackOnCollatz.SieveCRT
Its import closure is:
  SieveCRT -> SieveEnergy -> FiniteSquareSieve -> FiniteReindex
  -> Inputs -> Definitions -> Mathlib.
The isolated harness was updated to root SieveCRT. It remains scoped to
that exact dependency closure and does not add the donor package to the
Erdos687Jacobs Lake graph.

Important source status: SieveCRT and SieveEnergy are source candidates,
not yet recorded as native PASS. Precompile is valuable because it will
check these source candidates and create reusable imports if successful.

No precompile execution has occurred. No ! or !! signal yet.


## 18. D94 — exact multiplicity-adapted Selberg diagonalization

This is a new paper derivation, not yet a Lean declaration.

Let D be a finite downward-closed set of squarefree products of primes q≤u. For a fixed offset set A, put
  nu_q = |R_q(A)|,  g_q = nu_q/q,
  g(d)=product_{q|d}g_q,
  h(d)=product_{q|d}g_q(1-g_q).
Assume 1≤nu_q<q for every q in the prime support. Define the local CRT kernel
  K_A(d,e)=g(lcm(d,e))=rho_A(lcm(d,e))/lcm(d,e).

For each prime q the local 2×2 matrix, indexed by absence/presence of q in d and e, is
  [[1,g_q],[g_q,g_q]]
and has the exact factorization
  [[1,g],[g,g]]
   = [[1,0],[g,1]] * diag(1,g(1-g)) * [[1,g],[0,1]].
Equivalently, tensoring these local factorizations over q gives
  K_A(d,e)
    = sum_{r|d, r|e} h(r) g(d/r) g(e/r).
Therefore the quadratic form has the exact diagonalization
  Q_A(w)
    = sum_{d,e in D} w_d w_e K_A(d,e)
    = sum_{r in D} h(r)
        (sum_{d in D, r|d} w_d g(d/r))^2.
This is the variable-local-density analogue of the native
oddSquarefree_energy_diagonal theorem in AttackOnCollatz.SieveEnergy.

Set x_r = sum_{d:r|d} w_d g(d/r). Divisor Möbius inversion gives
  w_d = sum_{k:dk in D} mu(k) g(k) x_{dk}.
In particular the normalization w_1=1 is exactly
  sum_{r in D} mu(r)g(r)x_r = 1.
Cauchy in the diagonal coordinates yields
  Q_A(w) >= 1/G_A,
  G_A = sum_{r in D} mu(r)^2 g(r)^2/h(r)
      = sum_{r in D} product_{q|r} g_q/(1-g_q).
Equality is attained by
  x_r = mu(r)g(r)/(h(r)G_A)
      = mu(r)/(G_A * product_{q|r}(1-g_q)),
and the corresponding w_d is obtained by the displayed Möbius inversion.
Thus the exact optimal main quadratic energy is 1/G_A.

Degenerate case: if nu_q=q for some q, then every a modulo q is forbidden, so G_{p,A} is empty and that offset set contributes zero. It should be split off before applying the positive-kernel formula. For nonempty A, nu_q>=1. The nondegenerate case has 0<g_q<1.

This solves the main-term optimization for the D90 local density kernel. It does NOT control the absolute row error
  E_A(w)=sum_{d,e}|w_d w_e| rho_A(lcm(d,e)).
That error remains the decisive obstruction. The optimal main-term weights need not minimize E_A, and no estimate yet shows E_A fits the survivor budget.

## 19. D95 — error-aware optimization target

The correct weight-selection problem is now explicit:
  minimize Q_A(w) subject to w_1=1,
  while also proving E_A(w) <= E_budget(p,r)
  and keeping the pointwise large-prime majorant valid.

D94 gives the exact unconstrained minimum of Q_A. The next step is to evaluate the weighted error for its minimizer:
  E_A(w*) = sum_{d,e in D}|w*_d w*_e| rho_A(lcm(d,e)).
If this is too large, solve a constrained/regularized optimization with objective
  Q_A(w)+lambda E_A(w)
or impose a direct weighted-L1 constraint
  sum_d |w_d| sqrt(rho_A(d)) <= L_A.
No numeric or asymptotic bound for these quantities has been established in this pass.

## 20. Native donor mapping refined

The closest native mathematical donor is now twofold:

1. AttackOnCollatz.SieveEnergy
   - oddSquarefree_energy_diagonal
   - sieve_dual_readout
   - native_oddSquarefree_energy
   This is the exact single-density special case g_q=1/q of D94.

2. FrontierPrime.SW.SplitWeights.Gram
   - split_gram_union
   - splitDiagonal
   - split_plan_form
   with SplitWeights.Inversion:
   - split_transform
   - split_transform_sq
   - split_unit
   - split_bound
   This supplies a project-native exact Gram/dual-transform architecture for a nontrivial local density profile. Its local factors are based on (p-1)^-1 and (p-2)^-1, so it is structurally analogous but not identical to nu_q/q. The reusable part is the Gram-factorization and Möbius-inversion proof pattern, not a theorem that already has the D90 parameters.

Precompile priority remains:
  Batch A: SieveCRT -> SieveEnergy -> FiniteSquareSieve.
  Batch B: SplitWeights.Inversion + SplitWeights.Gram only if its dependency closure can be isolated without importing the full FRONTIER_PRIME graph.
  Batch C: RR/M40 deferred.

No native build/cache artifact exists. No ! or !! signal.


## 21. D96 — explicit optimal-weight formula and coefficient bound

For the D94 optimizer, Möbius inversion gives the explicit coefficient
  w_d* = (mu(d)/(G_A * product_{q|d}(1-g_q)))
          * sum_{k: dk in D, (k,d)=1}
              product_{q|k} g_q/(1-g_q).
Because D is downward closed, the inner sum is a sub-sum of the full
product over all primes q in the support but not dividing d:
  product_{q∤d}(1 + g_q/(1-g_q))
    = product_{q∤d}(1-g_q)^(-1).
Also
  G_A * product_{q|d}(1-g_q)
  >= product_{q∤d}(1-g_q)^(-1),
since G_A includes every squarefree subset of the support with the
same positive local factors. Hence
  |w_d*| <= 1.
For the full Boolean support consisting of every squarefree product
of the local primes, equality holds and w_d*=mu(d).

This is a useful coefficient bound, but the crude absolute row error
still satisfies only
  E_A(w*) <= sum_{d,e in D} rho_A(lcm(d,e)).
For full Boolean support, the right side factorizes as
  product_{q<=u}(1+3 nu_q).
This is generally far too large. Thus coefficient boundedness alone
does not close the error budget.

## 22. D97 — exact row-discrepancy refinement

For a fixed modulus l and a set R of rho distinct residues in [0,l),
write p = kl+s, 0<=s<l. Then
  # {0<=a<p : a mod l in R}
    = k*rho + |R intersect [0,s)|.
Therefore the centered row error is exactly
  |R intersect [0,s)| - rho*s/l.
This is sharper than the generic bound rho. It is controlled by the
discrepancy of R against the initial segment [0,s), and is zero if
R is uniformly distributed in that segment at the relevant scale.
The CRT residue set R is a product set modulo l, assembled from the
translated local sets R_q(A). Its initial-segment discrepancy is the
actual row-error object to estimate, rather than rho alone.

This is a new route: use CRT product structure to estimate interval
discrepancy of the residue family, potentially by a finite Fourier
factorization over q|l. It does not assume random residues. A usable
bound must be uniform in the prior labels a_q and offset set A.

D97 is an exact identity (AX). The needed uniform discrepancy estimate
is a WX provider and could substantially reduce the D92 weighted error
without changing the optimized main quadratic form.

## 23. Revised next receiver

The preferred receiver is now:
  finiteResidueSquareSum_le_energy_discrepancy
with:
- main term Q_A(w*) = 1/G_A from D94;
- coefficient bound |w_d*|<=1 from D96;
- exact CRT row discrepancy from D97;
- a uniform sum of those discrepancies against the finite d,e support.

This is better than bounding every row error by rho(l). The remaining
analytic question is whether the product residue sets R_l(A) have
enough initial-segment discrepancy uniformly over the arbitrary labels.

No Lean source or Lake dependency changes. No local execution, precompile
build, or CI request. No ! or !! signal.


## 24. CORRECTION to D96 coefficient bound

The previous D96 claim |w_d*|<=1 used a full Boolean-support product that is not available for the truncated divisor support D={squarefree n<=Dmax}. Downward closure does not imply closure under adjoining every squarefree factor. Withdraw |w_d*|<=1 for the truncated support.

The exact formula remains
  |w_d*| =
    [sum_{k:dk in D,(k,d)=1} t(k)]
    / [G_A * product_{q|d}(1-g_q)],
where t(k)=product_{q|k}g_q/(1-g_q), and
  G_A=sum_{m in D}t(m).
Since D is downward closed, every k with dk∈D also belongs to D. Hence the numerator is at most G_A, giving the valid bound
  |w_d*| <= product_{q|d}(1-g_q)^(-1).
This is the correct general coefficient bound. It may still grow with d and does not by itself control E_A.

If D is the full Boolean support of all squarefree products of the local primes, then the product factorization is exact and w_d*=mu(d), so |w_d*|=1. That special case is not the truncated level support used in the intended sieve.

D97's exact interval discrepancy identity is unaffected. The preferred receiver remains the weighted sum of exact CRT product-set discrepancies; no coefficient-size closure is claimed.


## 25. D98 — CRT product-set Fourier factorization

Let l=product_{q∈Q}q be squarefree and let
  R_l = {r mod l : r mod q ∈ R_q for every q∈Q},
where R_q⊂Z/qZ are the translated forbidden residue sets. Then |R_l|=rho(l)=product_q nu_q.

For any integer h, CRT and additive-character factorization give
  sum_{r∈R_l} exp(2πi h r/l)
   = product_{q|l} sum_{b∈R_q}
       exp(2πi h c_q b/q),
where c_q is the inverse of l/q modulo q (up to the fixed CRT convention). In particular the Fourier coefficient factors exactly into local sums.

For the initial-segment discrepancy
  Δ_l(R_l;s)=|R_l∩[0,s)| - s*rho(l)/l,
Fourier inversion gives
  Δ_l(R_l;s)
   = (1/l) sum_{h=1}^{l-1}
       (sum_{r∈R_l}exp(-2πihr/l))
       (sum_{a=0}^{s-1}exp(2πiha/l)).
This is exact. The h=0 term cancels the expected density.

The local sets have the special form
  R_q={a_q-kp mod q:k∈A}.
For h≠0, each local Fourier factor is a phase times
  sum_{k∈A} exp(-2πi h c_q p k/q).
Since p is invertible modulo q, the frequency is nonzero modulo q. Thus D98 reduces the row-discrepancy problem to products of nontrivial additive Fourier coefficients of the same offset set A, evaluated at CRT-rescaled frequencies.

Uniformly in arbitrary a_q, the phases disappear in absolute value. But for arbitrary A, the trivial bound for each local factor is |A|=r, and multiplying these bounds recovers rho(l). A saving requires a nontrivial aggregate bound over h for the product of Fourier coefficients of A, uniform in A and p. This is a genuine multiplicative/additive large-sieve problem, not supplied by the existing one-class interval count.

D98 is an exact Fourier identity and a sharper formulation of the D97 WX discrepancy target. It does not assert a saving.

## 26. Precompile mapping after D94–D98

The exact reusable project-native operator layers are:
- AttackOnCollatz.SieveCRT: interval residue counts and CRT row error for one residue.
- AttackOnCollatz.SieveEnergy: divisor Möbius inversion, LCM energy diagonalization, explicit one-dimensional Selberg weights.
- FrontierPrime.SW.SplitWeights.Gram/Inversion: exact Gram factorization and finite Möbius transform for a nontrivial local density model.

D94 is the generic local-kernel diagonalization that the new receiver must implement. D97/D98 specify the row-error interface. D95 is the remaining error-aware optimization problem.

The precompile target remains the isolated SieveCRT root. The SplitWeights donor is a second possible cache batch, but its dependency closure has not yet been reduced. No new import should be added to Erdos687Jacobs until cache identity is resolved.

No native worker compilation, cache receipt, or serious proof attempt exists in this pass.


## 27. D99 — exact mean-square prefix-discrepancy identity

Fix a modulus l and a set R⊆Z/lZ of size rho. Define
  f(a)=1_R(a)-rho/l,   a∈Z/lZ,
and the cyclic prefix discrepancy
  Δ(s)=sum_{0≤a<s} f(a),   0≤s<l.
Since sum_a f(a)=0, Δ(l)=Δ(0)=0 and
  Δ(s+1)-Δ(s)=f(s).

Use the unnormalized DFT
  fhat(h)=sum_{a mod l} f(a)e_l(-ha).
For h≠0, fhat(h)=Rhat(h), where
  Rhat(h)=sum_{a∈R}e_l(-ha).
Taking the DFT of the difference equation gives
  (e_l(h)-1) Δhat(h)=Rhat(h),
so
  Δhat(h)=Rhat(h)/(e_l(h)-1).
At h=0, Δhat(0)=sum_s Δ(s) is not forced to vanish, but the cyclic
difference equation only determines nonzero frequencies. Therefore the
exact Parseval identity is
  sum_{s mod l}|Δ(s)-mean(Δ)|^2
    = (1/l)sum_{h=1}^{l-1}
        |Rhat(h)|^2 / (4 sin^2(pi*h/l)).
This is the correct centered mean-square formula; omitting the centering
term would be an error.

The prime interval row error in D97 is Δ(s) at s=p mod l. Hence a
mean-square saving can be transferred to prime moduli only if the
remainders p mod l are sufficiently equidistributed over the relevant
prime family. This is where the RR progression input could re-enter:
for each fixed l, prime distribution among the l residue classes can
average |Δ(s)| or Δ(s)^2. But the modulus l=lcm(d,e) varies through
the Selberg support and may be as large as D^2. The current RR/M40
statement is a smoothed fixed-modulus estimate with modulus-dependent
error; no uniform summation over this l-range has been established.

Thus D99 gives an exact second-moment receiver and a precise RR interface:
  sum_{p in P} weight(p) * Δ_{l,d,e}(p mod l)^2
must be bounded after summing over the divisor pairs (d,e), with
explicit RR errors uniform for l≤D^2.
No such bound is currently proved.

Classification: D99 AX identity; prime-remainder averaging is WX provider.

## 28. D100 — prime-remainder averaging interface

For each squarefree l in the lcm support, define the residue statistic
  A_l(s)=sum_{(d,e):lcm(d,e)=l} c_{d,e} Δ_{l,d,e}(s),
where c_{d,e} are the optimized Selberg pair coefficients.
The total D90 error over p is
  sum_{p∈P} A_l(p mod l), summed over l.
Expand A_l in additive characters modulo l:
  A_l(s)=sum_{h mod l} alpha_l(h)e_l(hs).
Then a prime progression estimate for p mod l controls
  sum_{p∈P} A_l(p mod l)
through the character sums
  sum_{p∈P}e_l(hp).
The RR/M40 integrated estimate is not yet this unsmoothed prime character sum. A partial summation/differencing step and a uniform error summation over all l≤D² and h≠0 are required.

A viable transfer theorem would have to prove
  sum_{l≤D²} sum_{h≠0}
    |alpha_l(h)| * |sum_{p∈P}e_l(hp)|
  <= E_budget,
with all weights and ranges explicit. If the bound only holds for each fixed l with an error depending on log l, summing over the full Selberg support may lose the gain.

D100 is an exact Fourier interface plus a stated analytic receiver. It does not assert that RR/GRH already supplies the required estimate.

## 29. Precompile operator mapping update

The native modules to cache remain:
- AttackOnCollatz.SieveCRT: exact interval residue count and one-class CRT row error.
- AttackOnCollatz.SieveEnergy: lcm kernel, Möbius inversion, explicit Selberg diagonalization.
- FrontierPrime.SW.SplitWeights.Inversion and .Gram: a project-native finite-dimensional Gram/dual transform for nontrivial local densities.

D94 is the generic local-density Gram identity; D99 is the exact discrepancy second moment; D100 is the RR prime-remainder receiver. The native donor packages provide the algebraic proof patterns, not the missing D100 prime-character estimate.

Precompile state: source workspace prepared, but no authenticated native E-worker build or cache receipt. No ! or !! signal.


## 30. D101 — exact native donor specialization of D94

The FrontierPrime.SW.SplitWeights donor is not merely analogous to D94: it is an exact specialization of the D94 local kernel with
  g_q = 1/(q-1), for primes q>3 not dividing m.

Indeed:
  splitG(s) = product_{q in s} g_q,
  splitBeta(s)^(-1) = product_{q in s}(q-2),
and
  (q-2)*g_q^2 = g_q*(1-g_q) = h_q.
Therefore the native identity split_gram_union is exactly
  K(d,e)=sum_{r|d,r|e} h(r)g(d/r)g(e/r)
for this local profile. splitDiagonal and split_plan_form package the corresponding Gram and normalized Selberg plan.

This gives a concrete test fixture for the generic D94 theorem:
- instantiate the generic local profile at g_q=1/(q-1);
- compare its diagonal coordinates and normalizer G_A with splitBeta, splitG, and splitMass;
- derive the generic theorem so that the split-prime donor is a specialization lemma, not a separate proof.

For Erdős 687, the desired profile is g_q=nu_q(A)/q. It differs from the split-prime profile, but the combinatorial Gram factorization is identical whenever 0<nu_q(A)<q. Thus the reusable theorem should be parameterized by a finite prime index type and arbitrary rational local densities, with the degenerate nu_q=q factors split off.

## 31. Precompile priority revised

Batch A remains:
  AttackOnCollatz.SieveCRT
  -> SieveEnergy -> FiniteSquareSieve -> FiniteReindex.

Batch B is now promoted as the exact Gram test fixture:
  FrontierPrime.SW.SplitWeights.Inversion
  FrontierPrime.SW.SplitWeights.Gram
  import closure includes SplitWeights.Arithmetic, SplitWeights.Basis,
  TripleWeights.Support, TripleWeights.Inversion, TripleWeights.Gram,
  TripleWeights.Roots, Spine.ThreeForms, Spine.Diagonal, Spine.Kummer.
The parent FRONTIER_PRIME Lake graph additionally requires AttackOnPrimes
and TheEndOfRH, so do not import the whole package into Erdős. If
precompiling Batch B, use the existing FRONTIER_PRIME package on its
own native worker cache, preserving its own Mathlib433 dependency graph.

Batch A remains the only isolated precompile harness currently prepared.
Batch B is an identified existing package target, not yet isolated.

No Lean source lines were added in this round; this was a native source
inspection and mathematical interface update. No worker build/cache
receipt exists. No ! or !! signal.


## 32. Native precompile request submitted — SieveCRT Batch A

The isolated harness was corrected before submission:
- Added a pinned lake-manifest.json for the sole path dependency NativeMathlib433.
- Confirmed Lean 4.33.0.
- Corrected the documented Lake root to AttackOnCollatz.SieveCRT.
- Confirmed the source import chain:
  SieveCRT -> SieveEnergy -> FiniteSquareSieve -> FiniteReindex
  -> Inputs -> Definitions -> Mathlib.
- Kept the harness isolated from the full AttackOnCollatz Lake graph.

Immutable request:
  request_id: erdos687-sievecrt-precompile-e01-20261225-01
  source repository: randogelist/attack-on-stokes
  source commit: e93359c795ed25f550176565fe2bbba5b2fb3af2
  package: Erdos687Jacobs/precompile-square-sieve
  target: +Erdos687SquareSieveCache:leanArts
  worker: leaner-e-01
  scheduler repository: randogelist/test
  scheduler branch: main
  scheduler commit: 3018690728a70160e20009e176a24bbdbf85678a
  request readback: 95ef491933e366f4996f3d348da7a7093d6db5c9

Evidence:
  request publication acknowledged and exact five fields read back.
  State is SUBMITTED only. QUEUED/RUNNING/FINISHED not observed.
  No .olean/cache receipt claimed.
  This is precompile only; it is not a D12/D90 proof attempt.

Signal:
  ! = precompile-only request submitted.
  !! not emitted: no serious D12 proof attempt is running.

CI static audit:
  Consumer CI_WORKFLOW and ci/workflow.json were inspected.
  No scheduler/controller configuration defect was found.
  The harness had been missing its dependency manifest and its README
  described the wrong root; both were corrected before submission.
  No CI/GitHub polling was performed, consistent with the project rule.

Lean line delta:
  +0 Lean source lines. Changes were Lake manifest, harness README,
  and immutable scheduler request only.


## 33. CI correction — align the precompile foundation with Erdős

Static inspection of the consumer CI controller found a cache-key mismatch in the first harness:
- Erdos687Jacobs pins upstream package mathlib at db584cd6d46c92f209a44c0f1c829460d327499d.
- The first harness used a path dependency named NativeMathlib433.
- The controller derives the Mathlib cache foundation from a dependency named mathlib; with the alias NativeMathlib433, it would classify the package as lean-only and not select the target's compatible Mathlib cache.
- This is not a scheduler defect. It is a harness foundation mismatch.

Correction committed:
- The harness now requires upstream mathlib4 at the exact Erdos revision db584cd6d46c92f209a44c0f1c829460d327499d.
- Its lake-manifest copies the exact Erdos transitive dependency graph and changes only the root package name.
- Lean remains v4.33.0.
- The external source root remains AttackOnCollatz.SieveCRT.
- README now explicitly states that donor source compatibility against upstream Mathlib is what the build will test.

The original request remains immutable and bound to source commit e93359c795ed25f550176565fe2bbba5b2fb3af2. It may still build the NativeMathlib433 variant; its result must not be treated as compatible with Erdos' upstream Mathlib cache.

Corrected request submitted:
  request_id: erdos687-sievecrt-upstream-cache-e01-20261225-02
  source commit: 94beb816c089eefe50a7adcfd254be19688bfa3d
  package: Erdos687Jacobs/precompile-square-sieve
  target: +Erdos687SquareSieveCache:leanArts
  worker: leaner-e-01
  scheduler commit: 5915c1533abb30fcb31434c75cad8815e28670d1
  request readback: 9431e2fe2537514b813a9b9874f9953f0f11dd7e

Both requests are publication-acknowledged only. No QUEUED/RUNNING/FINISHED observations were made. No polling was performed. No compiler/cache receipt is claimed. The two requests are immutable and may execute serially on the assigned worker.

CI inspection:
- Consumer CI_WORKFLOW, ci/workflow.json, private unified-leaner.yml, plan_requests.py and build_package.py were read.
- Request schema, target syntax, package path, worker assignment and scheduler route are consistent.
- The actual defect found was the first harness's incompatible Mathlib dependency alias/cache foundation; it is corrected in the second request.
- No further scheduler/controller fix is indicated by static inspection.

Signal:
  ! = corrected precompile-only request submitted.
  !! = not emitted; no D12/D90 serious attempt running.

Lean source delta this round: +0 lines.
Lake/config changes only; no Lean declarations or source modules added.


## 34. CI static recovery audit — current scheduler route is valid

Re-read current randogelist/test/.github/workflows/unified-leaner.yml,
ci/plan_requests.py, and ci/build_package.py.

Confirmed:
- A push adding one immutable five-field request is the scheduler trigger.
- The planner validates repository, full commit, package-relative path,
  one Lake target, and worker label leaner-e-01.
- The build job is assigned [leaner-e, leaner-e-01], checks out the
  exact source commit, and invokes the native controller's pinned
  lake build TARGET on the E worker.
- The controller checks the source commit, package directory, toolchain,
  manifest, dependency revisions, Mathlib cache foundation and target
  syntax before build.
- The request target +Erdos687SquareSieveCache:leanArts is accepted by
  the controller's target grammar.
- The corrected harness has dependency name mathlib at the exact
  Erdos revision and copies the full target transitive manifest.
- The private provider's proposed production five-route API remains
  unimplemented, but it is not required for this existing native
  package work-check route.

CI conclusion:
  No further scheduler/controller fix is indicated by static inspection.
  The earlier harness cache-foundation mismatch is already corrected.
  The immutable requests remain SUBMITTED by publication acknowledgement.
  No lifecycle polling or state query was performed; QUEUED/RUNNING/
  FINISHED remain UNKNOWN. Do not infer a stuck worker from missing
  observation.

No code change to CI was necessary in this audit.

Signal:
  ! = precompile-only request submitted (corrected request).
  !! = not emitted; no D12/D90 serious attempt running.

Lean source delta this audit: +0 lines.


## 35. D102 — exact SplitWeights coefficient identification

The D94 optimal weights specialize exactly to the existing native
FrontierPrime.SW.SplitWeights coefficients, not merely to the same Gram
kernel.

Take g_q=1/(q-1), q>3, q∤m. Then:
  g_q/(1-g_q)=1/(q-2),
  (1-g_q)^(-1)=(q-1)/(q-2),
  h_q=g_q(1-g_q)=(q-2)/(q-1)^2.

For the downward-closed support D=family(m,J), the D94 normalizer is
  G_A = sum_{d in D} product_{q|d} g_q/(1-g_q)
      = sum_{d in D} product_{q|d}1/(q-2)
      = splitMass(m,J).

The D94 optimizer obtained by Möbius inversion is
  w_d* = mu(d)/G_A *
         product_{q|d}(1-g_q)^(-1) *
         sum_{k: dk in D, (k,d)=1}
             product_{q|k}g_q/(1-g_q).

Substituting the split profile:
  w_d* = mu(d)/splitMass *
         product_{q|d}(q-1)/(q-2) *
         sum_{k:dk in D,(k,d)=1} product_{q|k}1/(q-2).

Since D is downward closed and d,k are coprime, t=dk gives a bijection
between the inner index set and t∈D with d⊆t. Also
  splitBeta(t)=product_{q|t}1/(q-2).
Therefore
  w_d* = mu(d) * splitAbove(m,J,d) /
         (splitMass(m,J)*splitG(d))
        = splitCoef(m,J,d).
This is exactly the native declaration FrontierPrime.SW.splitCoef.

Thus the native split_transform, split_transform_sq,
split_gram_union, splitDiagonal, and split_plan_form are not just
a test fixture: they already implement the D94 optimal coefficients
for the split local-density profile.

For Erdős 687, replace 1/(q-1) by nu_q(A)/q. The same generic
Möbius-inversion formula gives the D90 optimal coefficients on any
finite downward-closed support. The remaining difference is the
weighted row discrepancy, not the Gram optimization.

This is an exact on-paper bridge D102. It does not resolve D95/D100.

## 36. Batch B precompile compatibility decision

FrontierPrime.SW.SplitWeights.Gram imports:
  SplitWeights.Arithmetic
  SplitWeights.Inversion
  TripleWeights.Gram
and transitively:
  TripleWeights.Support/Roots/Inversion
  Spine.ThreeForms/Diagonal/Sift/Aggregate/Kummer.
Spine.Kummer imports DedekindRH.Statement, supplied by the
TheEndOfRH package. The parent FRONTIER_PRIME Lake graph also requires
AttackOnPrimes and TheEndOfRH and inherits additional NativeMathlib433
path packages.

Therefore Batch B cannot be safely added to the Batch A isolated
workspace as a single extra root without importing a second Mathlib
package identity or pulling in the parent graph. Do not merge the two
cache foundations.

Batch B remains a separate native package/cache candidate. Before
submission, determine whether the authorized Leaner-01 cache already
contains the exact NativeMathlib433 graph and whether the existing
FRONTIER_PRIME package build target is sufficiently scoped. Do not
submit a whole-package build under the guise of a module-only precompile.

No Lean source or Lake changes made in this section.


## 37. D104 — aggregate offset-subset Fourier identity

The D98 local Fourier factor for a fixed offset set A is
  L_q(A;h,p)=sum_{k in A} exp(-2*pi*i*h*c_q*p*k/q).
For a fixed finite set Q of prime factors of the CRT modulus and a fixed
offset window J, consider the aggregate over every r-element offset set:
  T_r = sum_{A⊆J, |A|=r} product_{q∈Q} L_q(A;h_q,p).

Expanding the product first gives the exact identity
  T_r =
    sum_{f:Q→J, |im(f)|≤r}
      binom(|J|-|im(f)|, r-|im(f)|)
      product_{q∈Q} exp(-2*pi*i*h_q*c_q*p*f(q)/q).

Proof: choose one offset f(q)∈A from each local factor. For a fixed
function f, the number of r-subsets A containing im(f) is exactly
binom(|J|-|im(f)|,r-|im(f)|). Summing over f proves the identity.

This is an exact reordering of the D98 Fourier sum after summing over
all offset subsets A. It avoids taking absolute values separately for
each A and exposes the common offset window J. The resulting inner
sum is a weighted exponential sum over maps from the CRT prime set Q
to J. It may be attacked by grouping maps according to their image
partition and using the product structure in q.

Limitation: D90 uses moment weights depending on A through nu_q(A),
the optimal coefficients and the lcm support. Unless those coefficients
are constant on the relevant A classes or can be expanded into a
controlled combination of cardinality/collision statistics, D104 does
not directly sum the fully weighted D90 error. The identity identifies
the cancellation interface but does not prove a saving.

Classification: D104 AX identity; a weighted map-sum estimate uniform
in p and the CRT frequencies remains WX provider.

## 38. Batch B isolated SplitWeights harness

Prepared:
  Erdos687Jacobs/precompile-splitweights/
  root FRONTIER_PRIME.SplitWeights.Gram
  toolchain Lean 4.33.0
  dependencies NativeMathlib433 + TheEndOfRH
  excludes AttackOnPrimes and unrelated FRONTIER_PRIME roots.

The exact dependency closure is:
  SplitWeights.Gram
    -> SplitWeights.Arithmetic / SplitWeights.Inversion /
       TripleWeights.Gram
    -> TripleWeights.Support / Roots / Inversion
    -> Spine.ThreeForms / Diagonal / Sift / Aggregate / Kummer
    -> DedekindRH.Statement (TheEndOfRH).

Cache obstruction:
  The harness uses NativeMathlib433, not a dependency named mathlib.
  The current CI controller therefore classifies this as lean-only and
  cannot select the Erdős upstream Mathlib cache. Do not add a second
  Mathlib root merely to force a cache hit. The existing FRONTIER_PRIME
  package may have a warm NativeMathlib433 cache on E, but this has not
  been established by an allowed cache receipt/readback.

Decision:
  Batch B harness prepared but not submitted. First resolve whether the
  registered E-worker cache already contains the exact NativeMathlib433
  foundation, or whether the donor should be built through its original
  FRONTIER_PRIME package graph. Do not mislabel a full package build as
  a module-only precompile.

No Lean source lines added in this section.


## 39. Batch B submitted — isolated SplitWeights Gram precompile

The Batch B harness was read back before submission:
- Lake root: FRONTIER_PRIME.SplitWeights.Gram.
- Toolchain: Lean 4.33.0.
- Dependency graph: NativeMathlib433 + TheEndOfRH and the copied
  transitive path-manifest entries.
- It does not import AttackOnPrimes or build the full FRONTIER_PRIME root.
- It deliberately uses its own NativeMathlib433 foundation; it is not
  claimed to share the Erdős upstream Mathlib cache.

Immutable request:
  request_id: erdos687-splitweights-gram-precompile-e01-20261225-03
  source commit: 12b4940c62e683ba25ff6b48b0e0cdad9fb73856
  package: Erdos687Jacobs/precompile-splitweights
  target: +Erdos687SplitWeightsCache:leanArts
  worker: leaner-e-01
  scheduler repository: randogelist/test
  scheduler publication commit: d2d43090f04657dfabbb54063c81c9b946b0d7a7
  exact request readback: b9d2154fe341696c5c415e6aa8ed58e768ca0088

The request publication and exact five-field readback establish SUBMITTED
only. No QUEUED/RUNNING/FINISHED observation, no compiler receipt and no
.olean/cache receipt. No polling performed.

CI/static checks:
  - The isolated package has a package-local Lean 4.33.0 toolchain.
  - The root imports only the intended SplitWeights Gram dependency
    closure, including TheEndOfRH.
  - NativeMathlib433 is intentionally retained as its own foundation.
  - Controller will treat this as lean-only rather than upstream
    mathlib-cache reuse; this is acceptable only as a separate donor
    cache build and is not represented as reuse of Erdős' Mathlib cache.
  - No scheduler/controller defect identified; no CI source fix needed.

Signal:
  ! = Batch B precompile-only request submitted.
  !! = not emitted; no D12/D90 serious attempt running.

Lean source delta: +0 lines.
Lake/config source delta: Batch B harness was prepared in earlier rounds;
this round adds only the immutable request and register entries.


## 40. D105 — local multiplicity is exactly the offset residue cardinality

For fixed p and offset set A⊆J_p, the translated forbidden set is
  R_q(A)={a_q-kp mod q : k∈A}.
Since p is invertible modulo every q≤u, the affine map
  k ↦ a_q-kp (mod q)
is a bijection from the residue set A mod q onto R_q(A). Hence the exact identity
  nu_q(A)=|R_q(A)|=|A mod q|.
In particular:
- nu_q(A) is independent of the arbitrary prior label a_q;
- nu_q(A) is independent of p, apart from the invertibility condition;
- nu_q(A)=r whenever q>diam(A), hence for all q>|J_p|;
- the D94 local profile is determined solely by the collision pattern of A modulo the small primes.

This removes the adversarial labels from the Gram optimization itself. They remain only as translations of the CRT product set in the interval-discrepancy term.

Classification: AX, exact affine-bijection identity.

## 41. D106 — weighted collision-defect budget

Let r=|A| and nu_q=|A mod q|. Define the collision defect
  c_q(A)=r-nu_q(A).
Let A's residue classes modulo q have sizes n_1,...,n_nu. Then
  c_q(A)=sum_j(n_j-1)
         <= sum_j binom(n_j,2)
         = #{unordered pairs {k,k'}⊆A : k≠k', k≡k' mod q}.
Therefore, for any L≥diam(A),
  sum_{q≤L prime} c_q(A) log q
    <= sum_{k<k' in A} sum_{q|k-k', q prime} log q
    <= sum_{k<k' in A} log|k-k'|
    <= binom(r,2) log L.
The inequality is exact and uniform in the offset set. It uses only that
the product of distinct prime divisors of a nonzero difference divides
that difference.

Consequences:
- For q>L, c_q(A)=0.
- The total logarithmic weight of all primes where nu_q(A) differs from r is at most binom(r,2)log L.
- Any D95/D100 estimate may split into a universal r-dimensional large-prime profile and a sparse, collision-controlled small-prime correction.
- The correction is supported only on prime divisors of pairwise differences in A.

This is the first quantitative control of the A-dependent local-density profile. It does not yet bound the CRT interval discrepancy or the weighted Selberg row error, but it supplies a deterministic structural budget for them.

Classification: AX, exact collision accounting.

## 42. D107 — canonical factorization of the D90 local normalizer

For the full Boolean divisor support (before imposing a level cutoff), the D94 normalizer factorizes:
  G_A(full)=product_{q≤u} (1 + nu_q(A)/(q-nu_q(A)))
           =product_{q≤u} q/(q-nu_q(A)),
provided nu_q(A)<q for all q. If nu_q(A)=q, the corresponding offset fiber is empty and is split off.

Using D105–D106, write nu_q(A)=r-c_q(A). Then
  log G_A(full)
   = sum_{q≤u} log(q/(q-r+c_q)).
For q>diam(A), c_q=0, so this tail is the universal factor
  product_{diam(A)<q≤u} q/(q-r).
The exceptional small-prime correction is supported on q dividing some nonzero difference k-k' and has weighted collision budget
  sum_q c_q(A)log q <= binom(r,2)log L.
This isolates exactly where A-dependence enters the main-term optimizer.

Caution: the full Boolean product is a diagnostic identity. The actual Selberg support is truncated by d≤D, so its normalizer is a partial sum and does not factor completely. Do not substitute the full-product formula for the truncated G_A without a tail estimate.

Classification: AX identity for full support; truncated normalizer comparison remains to be quantified.

## 43. Precompile consequence

The generic D94 Lean theorem need not take arbitrary residue labels or p as parameters. It can take only:
  (i) a finite prime index type Q;
  (ii) local cardinalities nu_q with 1≤nu_q<q;
  (iii) a finite downward-closed squarefree support D.
D105 proves that the D90 instance supplies nu_q=|A mod q|. D106 supplies the deterministic collision budget used in later analytic estimates.

This makes the eventual Lean interface smaller and separates the concerns:
- generic finite Gram/weight theorem: purely algebraic, no p or labels;
- D105/D106: finite modular combinatorics;
- D95/D100: analytic discrepancy and prime averaging.

No Lean source lines added. No precompile request or worker lifecycle action in this section.


## 44. D90 serious Lean attempt submitted — one explicit admitted arithmetic endpoint

The user authorized the previously designated Leaner-01 worker. A serious package-level attempt was prepared and submitted.

New source:
  Erdos687Jacobs/Spine/D90Attempt.lean
  104 lines
  exactly one sorry, at d95_d100_large_prime_budget.

The module contains:
1. d90LargePrimes and d90ResidueHits, defining the exact terminal
   prime family and residue occupancy sets.
2. d90_exists_avoiding_large_primes, a proved finite union-bound
   receiver: aggregate occupancy below the initial survivor count
   produces a survivor avoiding every large-prime class.
3. D90InitialSurvivorData, isolating the initial small-prime survivor
   theorem and the selected R1.H1 growth majorant as explicit fields.
4. D90LargePrimeBudget, the exact remaining aggregate multi-occupancy
   inequality.
5. d95_d100_large_prime_budget, the sole admitted analytic endpoint.
6. d12Input_of_d90, the explicit conversion from initial survivors
   plus the aggregate large-prime budget to the existing D12Input.
7. d12_conditional_attempt, the resulting serious conditional attempt.

The package root Erdos687Jacobs.lean now imports
Erdos687Jacobs.Spine.D90Attempt.

Immutable request:
  request_id: erdos687-d90-serious-attempt-e01-20261225-04
  source commit: 94145838cc0250eabf43e95887d24d6562d0c492
  package: Erdos687Jacobs
  target: +Erdos687Jacobs:leanArts
  worker: leaner-e-01
  scheduler publication commit: 6a8fd0c2fad7dd6695980189e47d37278aa88928
  exact request readback: 3a41b7676d65d6ac28dffcdc673dd226df48ad68

State: SUBMITTED by publication acknowledgement and exact readback.
No QUEUED/RUNNING/FINISHED observation was made. Per project rule,
do not poll CI/GitHub state. Therefore the !! running signal is not yet
authorized; it will be emitted only after a genuine RUNNING observation.

The attempt is not a closure proof: the one sorry explicitly marks
D95/D100. Compilation and diagnostics are still outstanding.

Lean source delta this round: +104 lines in D90Attempt.lean.
Additional package-root delta: +1 import line.
Total Lean source delta: +105 lines.


## 45. CI/source correction — D90 attempt resubmitted

Static source inspection found two issues before relying on the serious attempt:
1. The growth field uses the scoped =O[atTop] notation, so the module must activate open Filter and open scoped Asymptotics.
2. The finite-union contradiction previously passed n∉H where the existential required the actual avoidance predicate. It now constructs hAvoid : ∀ p∈P, n%p ≠ a p%p explicitly from n∉P.biUnion ... and Finset.mem_biUnion.

Both corrections are committed in D90Attempt.lean. The one admitted arithmetic endpoint remains unchanged:
  d95_d100_large_prime_budget.

Corrected immutable request:
  request_id: erdos687-d90-serious-attempt-e01-20261225-05
  source commit: d8b44c53d64830bfb2a19c5b960f5a04917e993c
  package: Erdos687Jacobs
  target: +Erdos687Jacobs:leanArts
  worker: leaner-e-01
  scheduler publication commit: 322a8c17360423f6423d21e39c2cbcf91d14646b
  exact request readback: e4bcf50dbf7830e3ad5d28534075e47a2e360b2d

The previous request remains immutable at the earlier source commit. The corrected request is SUBMITTED by publication acknowledgement and exact readback only. No QUEUED/RUNNING/FINISHED observation; no polling. !! is therefore not emitted.

CI static audit: current workflow/planner/controller target syntax and five-field request schema remain valid. No scheduler defect found. The source-level proof issue and missing scope activation were corrected. The request targets the corrected full package commit.

Lean delta for this correction:
  D90Attempt.lean: 104 -> 114 lines, +10.
  Package root import: +0 this round.
  Net Lean source delta: +10 lines.
  Sorry count: remains exactly 1.


## 46. D108–D109 — collision-pair strengthening and truncated normalizer comparison

Let r=|A|, nu_q=|A mod q|, c_q=r-nu_q, and let
  P_q(A)=#{unordered pairs {k,k'}⊆A : k≠k', k≡k' mod q}.
If the q-residue fibers have sizes n_1,...,n_nu, then
  P_q=(sum_j n_j^2-r)/2.
By Cauchy, sum n_j^2 >= r^2/nu_q, hence
  P_q >= r(r-nu_q)/(2nu_q)=r*c_q/(2nu_q).
Thus
  c_q/nu_q <= 2P_q/r.
Summing with log q and using that each pair difference has total
prime-divisor logarithm at most log|k-k'|<=log L gives the stronger
weighted estimate
  sum_{q<=L prime} (c_q/nu_q) log q
    <= (2/r) sum_q P_q log q
    <= (r-1) log L.
This improves the previous c_q-only bound by a factor of order r.

For q>r define the universal r-profile
  t_q^0=r/(q-r)
and the actual local Selberg factor
  t_q=nu_q/(q-nu_q).
Their ratio is exactly
  t_q/t_q^0
    = (nu_q/r)*(q-r)/(q-nu_q)
    = 1 / [(1+c_q/nu_q)*(1+c_q/(q-r))].
Therefore
  log(t_q^0/t_q)
    = log(1+c_q/nu_q)+log(1+c_q/(q-r))
    <= c_q/nu_q+c_q/(q-r).

For q>2r, nu_q<=r implies c_q/(q-r)<=c_q/r<=c_q/nu_q, so
  sum_{2r<q<=L} log(t_q^0/t_q)
    <= 2 sum_{q>2r} c_q/nu_q
    <= 2(r-1)log L/log(2r).

For r<q<=2r, use the crude uniform bound
  log(t_q^0/t_q)
    <= log r + log(2r/(q-r))
    <= 2 log(2r),
and there are at most r integers in this range. Hence the total loss
there is at most 2r log(2r).

Define the universal truncated normalizer on the large-prime-only
support by
  G_r^>(D)=sum_{d∈D, all prime factors q of d satisfy q>r}
             product_{q|d} r/(q-r).
For any finite downward-closed squarefree support D and actual
normalizer
  G_A(D)=sum_{d∈D} product_{q|d} nu_q/(q-nu_q),
the termwise comparison gives
  G_A(D) >= exp(-E(r,L))*G_r^>(D),
where
  E(r,L)=2r log(2r)+2(r-1)log L/log(2r),
provided L>=diam(A), and empty/degenerate local fibers are split off.
Reason: every q>r local ratio is <=1; the product of all such ratios
is at least exp(-E), and D's downward closure ensures the large-prime
only support is contained in D. Terms containing small primes q<=r
are nonnegative and may be discarded.

This is a nontrivial lower bound for the actual truncated Selberg
normalizer, not merely the full Boolean product. It isolates the
collision penalty and may be inserted into the D95 main-term side.

Caution: this only controls the optimized main quadratic form 1/G_A.
It does not bound the weighted row discrepancy E_A(w*) or D100's
prime-remainder averaging. It therefore does not close D82/D90.

Classification: D108 pair-collision inequality AX; D109 truncated
normalizer comparison AX on paper, subject to the stated finite-support
and nondegeneracy hypotheses.

No Lean source or Lake changes. No compilation or worker-state action.


## 47. D110 — exact local Fourier second moment over offset subsets

Let J be a finite interval of N distinct integers, q prime, and ξ a
nonzero frequency modulo q. Put z_k=e_q(ξk). For every r with
2≤r≤N, expand the square and count how often a fixed index or a fixed
ordered pair occurs in an r-subset:
  Σ_{A⊆J, |A|=r} |Σ_{k∈A} z_k|²
    = binom(N-1,r-1)N
      + binom(N-2,r-2)(|Σ_{k∈J}z_k|²-N)
    = binom(N-2,r-2)|Σ_{k∈J}z_k|²
      + binom(N-2,r-1)N.
For r=1, the identity is simply |Σ_{k∈J}|z_k|²=N.

Since J is an interval, the geometric-series estimate gives
  |Σ_{k∈J} e_q(ξk)|
    ≤ min(N, 1/(2||ξ/q||)),
where ||·|| is distance to the nearest integer (a harmless absolute
constant may be inserted depending on the exponential convention).
Thus the average local Fourier energy over all r-subsets is explicitly
controlled by a binomial main term plus a single geometric-series term.

For the translated residue family
  R_q(A)={a_q-kp mod q:k∈A},
the phase from a_q and the invertible dilation by p do not change the
absolute values. Therefore D110 is uniform in the arbitrary labels and
in p, provided q∤p.

This is a new exact input to D104/D98: it controls the second moment
over A of each local Fourier factor. It does not by itself control
the product over many q for one common A. A valid next step must use
Hölder with sufficiently high local moments, a decoupling argument,
or a collision-pattern decomposition; multiplying the local second
moments as if A factored independently across q would be invalid.

Classification: D110 AX identity and local estimate. The cross-prime
product moment needed by D100 remains WX.

## 48. Lean/precompile decision after D110

D110 is finite combinatorics plus a geometric sum, and is suitable for
a small standalone Lean module after the generic finite Gram interface
is attached. It does not depend on the unresolved D95/D100 prime
averaging theorem.

Do not add it to the serious D90 attempt yet: first establish the
generic local Fourier second-moment lemma and its exact finite interval
indexing, then attach it as an auxiliary theorem. This avoids creating
another package-level compile cycle while the current D90 request is
unobserved.

No Lean source or Lake changes in this round. No new precompile request.


## 49. D111 — exact cross-prime product second moment by partition Möbius inversion

This is the first exact joint moment for the common offset set; it does not assume independence across primes.

Let Q be a finite index set of CRT primes, let J be an N-element interval, and for each q∈Q fix a frequency θ_q∈R/Z. Define
  L_q(A)=Σ_{k∈A} e(θ_q k),  |A|=r.
Then
  M_Q(r)=Σ_{A⊆J, |A|=r} Π_{q∈Q}|L_q(A)|².

Create the 2|Q|-element position set
  U=Q×{+,-}.
For u=(q,+), put λ_u=θ_q; for u=(q,-), put λ_u=-θ_q.
Expanding every square gives
  M_Q(r)=Σ_{f:U→J, |im f|≤r}
      binom(N-|im f|, r-|im f|)
      e(Σ_{u∈U} λ_u f(u)).

Group maps f by their exact kernel partition π=ker(f), a set partition of U. For a partition π with b blocks, its labels are an injective map from π's blocks into J. Let
  Θ_B=Σ_{u∈B}λ_u
for each block B∈π. Then
  M_Q(r)=Σ_{π∈Part(U), |π|≤r}
      binom(N-|π|,r-|π|)
      Inj_J(Θ_B : B∈π),
where
  Inj_J(Θ_B)=Σ_{injective x:π→J} Π_{B∈π} e(Θ_B x(B)).

The injective sum has the exact partition-lattice Möbius formula
  Inj_J(Θ_B)
    =Σ_{σ∈Part(π)}
       μ(π,σ) Π_{C∈σ}
          S_J(Σ_{B∈C}Θ_B),
where σ ranges over coarsenings of π and
  μ(π,σ)=Π_{C∈σ}(-1)^(|{B∈π:B⊆C}|-1)
                              (|{B∈π:B⊆C}|-1)!,
and
  S_J(α)=Σ_{k∈J}e(αk).
This is ordinary Möbius inversion on the partition lattice, equivalently inclusion-exclusion for collisions among the block labels.

Since J is an interval,
  |S_J(α)|≤min(N, 1/(2||α||))
for nonintegral α, with the trivial bound N at α=0. Thus the full joint moment is explicitly bounded by a finite sum over two nested partition lattices, with each term a product of geometric sums at aggregate frequencies.

For the D98 frequencies θ_q = -h_q c_q p/q, each local frequency is nonzero modulo q when h_q≠0 and p is invertible mod q. However, aggregate frequencies Σ_{u∈B}λ_u can vanish or nearly resonate across distinct q. Such resonances must be counted; it is invalid to apply the local nonzero-frequency bound to every aggregate block frequency.

This is the exact cross-prime second-moment receiver missing after D110. It exposes the only possible cancellation mechanisms:
- partition blocks whose aggregate frequency is nonzero and separated from integers;
- resonant blocks with aggregate frequency zero or near zero;
- combinatorial multiplicities from the partition Möbius coefficients.

A D100 closure would follow from a uniform bound for the weighted partition sum after summing over CRT moduli and prime remainders. No such bound is yet established.

Classification: D111 exact finite identity (AX); uniform resonant partition-sum estimate remains WX.

## 50. Pre-Lean receiver decision

D111 is finite combinatorics and a geometric-sum estimate. A Lean module can formalize the exact identity independently of the unresolved analytic estimate, but it should be kept out of the D90 serious package until:
1. the generic finite partition/Möbius API is chosen;
2. the exact complex exponential conventions are fixed;
3. the target-level bound is derived on paper.

No Lean source or Lake changes this round. No new precompile request. Prior A/B requests remain submitted with no lifecycle/cache evidence newly observed. No !/!! status change.


## 51. D111 formalization submitted to Leaner-02

New Lean module:
  Erdos687Jacobs/Spine/D111Attempt.lean
  49 lines, one explicit sorry at d111_cross_prime_moment_expand.

The statement formalizes the finite cross-prime second-moment expansion:
- left side: sum over r-element subsets of the offset window;
- local factors: squared complex Fourier sums over the same subset;
- right side: signed assignments from Q×Bool to the offset window;
- assignments grouped by their finite image;
- binomial coefficient counts the r-subsets containing that image.

The package root now imports D111Attempt.

Immutable request:
  request_id: erdos687-d111-cross-prime-moment-e02-20261225-06
  source commit: 3dc24628981f3150c71dd7ec6c1d04a8fc794607
  package: Erdos687Jacobs
  target: +Erdos687Jacobs:leanArts
  worker: leaner-e-02
  scheduler publication commit: 31638eeb7a1024e153d61ae4460af1a046b98a79
  exact request readback: 893e1d9e9f97f136019909b318fc283c06427e92

State: SUBMITTED by publication acknowledgement and exact five-field readback.
No QUEUED/RUNNING/FINISHED observation. No polling performed.
Therefore !! is not emitted yet. This is a D111 formalization attempt,
not a D90 closure result. The package also contains the existing D90
admission; the two explicit admissions are in separate endpoint modules.

Lean source delta:
  D111Attempt.lean: +49 lines.
  Erdos687Jacobs.lean: +1 import line.
  Total: +50 Lean source lines.


## 52. D111 formalization refinement — extension-count lemma closed

Pinned Mathlib source Mathlib/Data/Finset/Powerset.lean at
db584cd6d46c92f209a44c0f1c829460d327499d provides the exact API:
  Finset.card_filter_powersetCard_subset.

Added to D111Attempt.lean:
  d111_count_extensions
This theorem proves that, for a fixed image I contained in the attached
offset window, the number of r-element offset sets containing I is
  choose(|J|-|I|, r-|I|).
The proof is a direct specialization of the pinned Mathlib theorem;
the required subset inclusion follows from Finset.mem_attach.

The remaining D111 theorem can now be organized as:
1. Expand each local product into a sum over signed assignments.
2. Sum over offset subsets A and assignments f with image(f)⊆A.
3. Swap the finite sums.
4. Apply d111_count_extensions to count the A extending image(f).

This removes the binomial coefficient/counting step from the admitted
core. The remaining proof is the finite product-to-assignment expansion
and sum reindexing.

Current D111Attempt source readback:
  63 lines, exactly one sorry.
Previous submitted D111 commit remains immutable; this refinement is
not yet submitted. No compilation or worker result claimed.

Lean source delta this round:
  D111Attempt.lean: 49 -> 63 lines = +14.
  Package-root imports: +0.
  Total: +14 Lean lines.


## 53. D111 refined source resubmitted to Leaner-02

The refined 63-line D111Attempt source, including the proved
d111_count_extensions helper, has been submitted as a new immutable
request. The earlier request remains unchanged and targets the original
49-line source.

New request:
  request_id: erdos687-d111-cross-prime-moment-e02-20261225-07
  source commit: 6e4d5722b8c0bed28f773328e5f3410720ab489e
  package: Erdos687Jacobs
  target: +Erdos687Jacobs:leanArts
  worker: leaner-e-02
  scheduler publication commit: 07573395c760ab97297bf39810f44ac56ececaf1
  exact request readback: 7ae79a9c97ae66ac6fc65c4eaf8f4ab7b7f97dc8

State: SUBMITTED by publication acknowledgement and exact five-field
readback. No QUEUED/RUNNING/FINISHED observation; no polling.
The source still contains one explicit sorry in
d111_cross_prime_moment_expand. No compilation or proof closure claimed.

Lean source delta for this resubmission: +0 lines; it submits the
already-recorded 63-line source snapshot.


## 54. D111 — exact pinned Mathlib expansion API identified

Pinned Mathlib revision:
  db584cd6d46c92f209a44c0f1c829460d327499d

Source:
  Mathlib/Algebra/BigOperators/Ring/Finset.lean

Exact declaration:
  Finset.prod_univ_sum

Its statement expands a product of finite sums over a dependent family into a sum over Finset.piFinset:
  ∏ i, ∑ j ∈ t i, f i j
    = ∑ x ∈ piFinset t, ∏ i, f i (x i).

This is the exact distributivity operator needed for D111. Apply it with
the index type Q×Bool and the common finite set A of attached offsets.
The Boolean coordinate chooses z(q,k) or star(z(q,k)); Fintype.prod_sum_type
then recombines the two Boolean fibers into each local squared Fourier sum.

The remaining finite reindexing has a precise route:
1. Replace each product of local sums by Finset.prod_univ_sum.
2. Interpret membership in piFinset (fun _ => A) as range(f) subset A.
3. Exchange the finite sums over A and f.
4. Group each assignment by d111SignedImage J f.
5. Count A containing that image using the already proved
   d111_count_extensions, i.e. card_filter_powersetCard_subset.

Thus D111's remaining proof is not an analytic problem and does not
require partition-lattice Möbius inversion in Lean. The assignment/image
counting approach is shorter and uses pinned native Mathlib APIs.

Caution: the exact prod_univ_sum source was inspected at the pinned
Mathlib revision; the dependent piFinset membership/reindexing steps
still need explicit Lean proofs. Do not remove the remaining sorry until
those steps are kernel-checked by the authorized worker.

No Lean source lines changed in this pre-Lean pass. No request submitted.


## 55. D111 resubmitted to Leaner-02 — latest source snapshot

New immutable request:
  request_id: erdos687-d111-cross-prime-moment-e02-20261225-08
  source commit: 62770bb59dc250a21ae60222056556b234d8e388
  package: Erdos687Jacobs
  target: +Erdos687Jacobs:leanArts
  worker: leaner-e-02
  scheduler publication commit: e308ea3e11d7f3fb1a7fc556d149ac6b374dd236
  exact request readback: 9ed5389aa371c3d1d2c9341e54d95addcbafecda

The submitted source is the current 63-line D111Attempt.lean and the
package root imports it. It includes the proved d111_count_extensions
helper. The main d111_cross_prime_moment_expand theorem still has one
explicit sorry; this submission asks the worker to compile the current
attempt and provide diagnostics, not to certify the identity.

The pinned Mathlib prod_univ_sum route is recorded as the intended
short proof plan, but has not yet been implemented in source. No claim
that the remaining admission was removed.

State: SUBMITTED by publication acknowledgement and exact request
readback. No QUEUED/RUNNING/FINISHED observation; no polling.
!! not emitted.

Lean source delta for resubmission: +0 lines; submitted current
63-line snapshot.


## 56. D111 assignment layer implemented in Lean source

The current D111Attempt.lean now includes two concrete finite-algebra
helpers in addition to the earlier extension-count theorem.

1. d111_signed_product_expand formalizes the product-of-local-sums
   expansion using the exact pinned Mathlib theorem
   Finset.prod_univ_sum. The dependent product namespace is
   Fintype.piFinset (corrected from the initially written Finset
   namespace after inspecting Mathlib/Data/Fintype/Pi.lean).
2. d111_mem_signed_assignments_iff states that an assignment belongs
   to the dependent product of A exactly when its image is contained
   in A. The proof is simp using Fintype.mem_piFinset and the
   definition of d111SignedImage.

Together with d111_count_extensions, the source now contains the
three structural steps required for the D111 reindexing:
  product expansion;
  image-containment characterization;
  extension count/binomial multiplicity.

The main d111_cross_prime_moment_expand still has exactly one sorry.
The remaining work is the finite sum exchange and grouping by image,
including the bridge between the original product of squared local
sums and the signed Bool-indexed product. No theorem is claimed
kernel-verified in this environment.

Current source readback:
  D111Attempt.lean = 98 lines.
  sorry count = 1.
  package root already imports D111Attempt.

Lean source delta this round:
  prior source = 63 lines;
  current source = 98 lines;
  delta = +35 lines.
  The namespace correction changes no line count.

No new Leaner request submitted. The prior immutable request targets
the earlier 63-line source snapshot. New source should be resubmitted
only after the remaining finite reindexing proof is completed or the
worker is explicitly asked for scoped diagnostics.


## 57. D111 admission-free finite identity submitted to Leaner-02

The D111 main theorem now has no sorry in source. Added the missing
finite bridge lemmas:
- d111_local_square_eq_signed_product: rewrites the product of local
  squared Fourier sums as the signed Bool-indexed product.
- d111_sum_over_extensions: sums a constant over all r-subsets
  containing a fixed assignment image and obtains the binomial factor.
- d111_exchange_filtered_sums: exchanges the finite offset and
  assignment sums while preserving the image-containment predicate.

Together with the existing:
- d111_signed_product_expand via pinned Mathlib Finset.prod_univ_sum;
- d111_mem_signed_assignments_iff via Fintype.mem_piFinset;
- d111_count_extensions via Finset.card_filter_powersetCard_subset;

the main proof now:
1. rewrites each local square as the signed product;
2. expands to assignments using prod_univ_sum;
3. converts dependent-product membership to image containment;
4. exchanges the finite sums;
5. counts extensions of each image;
6. handles the impossible image-cardinality branch by emptiness.

Current source readback:
  D111Attempt.lean: 177 lines.
  sorry count: 0.
  package root imports D111Attempt.

Immutable Leaner-02 request:
  request_id: erdos687-d111-complete-finite-identity-e02-20261225-09
  source commit: 14fa68354f28358b8ddae13479574cbdc3cab2a1
  package: Erdos687Jacobs
  target: +Erdos687Jacobs:leanArts
  worker: leaner-e-02
  scheduler publication commit: a35bdd9a4af539295ceff9e4ba97e47d782b57f8
  exact request readback: ab94694267b734203a1ea6afacd3465da9954b2a

State: SUBMITTED by publication acknowledgement and exact request readback.
No QUEUED/RUNNING/FINISHED observation. No polling. The source is
admission-free for D111, but compilation/kernel verification is pending.
Therefore !! is not emitted yet.

This closes the finite combinatorial D111 identity at source level;
it does not close the separate D90 D95/D100 arithmetic endpoint.

Lean source delta this round:
  prior source: 98 lines;
  current source: 177 lines;
  delta: +79 lines.
  no package-root import change.


## 37. Native worker evidence and root-registration corrections

Batch C — FrontierPrime.Spine.Sieve:
- Corrected request: erdos687-frontier-sieve-rootfix-e01-20261225-02.
- Worker run: 51713741326, Leaner-01.
- Native build: 8,706 jobs, exit code 0.
- Exact source commit: c1b4f006b27343855b41719edc254c9ad1ceeb18.
- This is a genuine precompile PASS for the copied FrontierPrime finite
  Selberg/error-budget module under the Erdős Mathlib pin.

Batch A — SieveCRT:
- The explicit root wrapper first failed because AttackOnCollatz was not
  registered as a Lake library (unknown module prefix AttackOnCollatz).
- Corrected harness now registers AttackOnCollatz as a Lake library and
  requests +AttackOnCollatz:leanArts.
- Fresh request: erdos687-sievecrt-libraryfix-e01-20261225-04.
- Publication acknowledged and read back; worker state is QUEUED at last
  observation. No compilation result yet.

Batch D — D111:
- First request failed because D111Operator was not registered as a Lake
  library (unknown module prefix D111Operator).
- Corrected Lake library: D111Operator; target +D111Operator:leanArts.
- Fresh request: erdos687-d111-libraryfix-e01-20261225-02.
- Publication acknowledged and read back; no worker result yet.

Batch E — DFT:
- First request was cancelled by runner shutdown before compiler execution.
- Corrected Lake library: FRONTIER_WITNESS; explicit root module added;
  target +FRONTIER_WITNESS:leanArts.
- Fresh request: erdos687-dft-libraryfix-e01-20261225-02.
- Publication acknowledged and read back; no worker result yet.

No scheduler/controller defect is indicated. The observed failures were
Lake library registration/root issues in isolated cache workspaces.
No polling is performed; missing lifecycle observations remain UNKNOWN.

## 38. Batch F — generic first-removal ledger operator

A new isolated operator is extracted from the project source
sieg-und-heil/MasterPackage/SieveLedgerEdges_uncompiled.lean.

New source:
  Erdos687Jacobs/precompile-ledger/FirstRemovalLedger.lean

Declarations:
- Erdos687FirstRemoval.removal
- Erdos687FirstRemoval.removal_subset
- Erdos687FirstRemoval.ledger_conservation

The generic ledger identity is:
  card(S N) + sum_{i<N} card(S_i \ S_{i+1}) = card(S_0),
under the nestedness hypotheses S_{i+1} ⊆ S_i.
It records exact first-removal conservation without importing the donor's
affine-form/Goldbach dependencies.

Mathematical limitation:
This identity eliminates double counting but supplies no bound on any
individual removal class. It does not prove D12's uniform
survivor-conditioned occupancy estimate or the aggregate removal budget.

Immutable request:
  erdos687-first-removal-ledger-precompile-e01-20261225-01
  source commit 26f5bb44475be9c7f036d26b613eec16dd0dfd23
  package Erdos687Jacobs/precompile-ledger
  target +FirstRemovalLedger:leanArts
  worker leaner-e-01
  scheduler publication 83d27ee7b63100b46b541f2029628c65b8d90402

State: SUBMITTED by publication acknowledgement. No QUEUED/RUNNING/
FINISHED observation, compiler result, or cache receipt claimed.

Lean source delta for Batch F:
  FirstRemovalLedger.lean: +40 lines.
  Main Erdős theorem spine: +0 lines.
Signal: ! precompile-only submission. No !! serious attempt observed RUNNING.


## 39. CI failure repair and narrowed precompile targets

Native evidence:
- Batch C FrontierPrime: PASS, run 51713741326, 8,706 jobs, exit 0.
- Batch E FrontierWitness DFT: PASS, run 51715049392, 2,009 jobs, exit 0; modules Grid, DFT and library root built.
- Batch A broad AttackOnCollatz.SieveCRT: FAILED, run 51714641761.
  The source closure is not compatible with the target upstream Mathlib
  pin: FiniteSquareSieve has real syntax/API/proof errors at lines 41,
  173, 165 and 294. Do not retry the full donor unchanged.
- Batch D full D111: FAILED, run 51715044440.
  Errors at D111Operator.lean lines 67, 83, 103, 105 and 153. The
  cross-prime expansion is not compiled.

Batch D narrowed core:
- New `D111Core.lean` contains only the initial five declarations whose
  proof bodies had no diagnostics in the full-module compiler log:
  d111LocalFourierSum, d111SignedImage, d111_count_extensions,
  d111SignedFactor, d111_signed_product_expand.
- Library/target: D111Core / +D111Core:leanArts.
- Source commit: dedb03582697c7faca71bcc7014454b73fc6fdb3.
- Request: erdos687-d111-core-precompile-e02-20261225-01.
- Assigned worker: leaner-e-02.
- This is not the D111 cross-prime moment expansion.

Batch G — isolated CRT interval row operator:
- Extracted the exact intervalResidue, intervalResidue_card_bounds and
  intervalResidue_error_le_one source from AttackOnCollatz.SieveCRT.
- Defined the positive interval directly, avoiding the unrelated
  FiniteSquareSieve dependency closure.
- Source: precompile-crt-row/CRTRow.lean, 96 lines.
- Library/target: CRTRow / +CRTRow:leanArts.
- Source commit: 2f752c8238354b85c25f5fc01e79477c51b30f1f.
- Request: erdos687-crt-row-precompile-e03-20261225-01.
- Scheduler publication: f8d9f753fd3a31ec28e98f223fd978845c80db07.
- Assigned worker: leaner-e-03.
- This is an ambient interval row estimate, not the survivor-conditioned
  D12 estimate.

Batch F first-removal ledger remains submitted on E-01; no native result
is yet recorded. The prior D111 and DFT wrapper requests are not retried:
their corrected/narrowed successors have new immutable IDs.

Signal:
- ! — batches C and E have native precompile PASS; narrowed D and G
  submitted for precompilation.
- !! — no serious D12/D95/D100 mathematical closure attempt is observed
  RUNNING.

Lean source delta from this repair:
- D111Core: +60 lines.
- CRTRow: +96 lines.
- Total new Lean source: +156 lines.
- Main Erdős theorem spine: +0 lines.


## 40. Latest native outcomes and CRT row correction

Batch D — narrowed D111 core:
- Request: erdos687-d111-core-precompile-e02-20261225-01.
- Run: 51715821468; assigned worker Leaner-02.
- Target: +D111Core:leanArts.
- Result: FINISHED, exit 0.
- The five finite local Fourier/core declarations in D111Core are now
  native compiled. This does not compile the full D111Operator or its
  cross-prime expansion theorem.

Batch G — isolated CRT row:
- First request: erdos687-crt-row-precompile-e03-20261225-01.
- Run: 51715869126; assigned worker Leaner-03.
- Failed at two arithmetic proof steps in CRTRow.lean, lines 45 and 55.
- Correction: replace the lower-bound omega step by an explicit
  positivity-to-successor bound and replace the upper range omega step
  by Nat.lt_succ_of_le.
- Corrected source commit: ffe882d87ed2eb6635e0412081db25c63b9a7510.
- Fresh request: erdos687-crt-row-precompile-e03-20261225-02.
- Target: +CRTRow:leanArts; worker Leaner-03.
- Scheduler publication: 9c15f8c0e53adc18812bd3a262114ace4758d57b.
- Publication acknowledged. No new worker lifecycle state yet.

Batch F — first-removal ledger:
- Corrected request: erdos687-first-removal-ledger-fix-e01-20261225-02.
- Run: 51716063243; worker Leaner-01.
- At last observation the native build job remained RUNNING.
- No compiler result is claimed.

Confirmed successful precompile targets now include:
  FrontierPrime.Spine.Sieve (Batch C),
  FRONTIER_WITNESS.Spine.Grid / DFT (Batch E),
  D111Core (Batch D narrowed core).

Signal: `!` — precompile only; D111Core newly passed and CRT row
corrected/resubmitted.
Signal `!!` remains withheld: no serious D12/D95/D100 proof attempt
is observed RUNNING.

Lean source delta this pass: +0 lines (two existing proof lines edited;
no new Lean declarations).


## 41. Batch G native PASS and first-removal proof repair

Batch D — D111 core:
- Request: erdos687-d111-core-precompile-e02-20261225-01.
- Run 51715821468; worker Leaner-02.
- FINISHED, exit 0.
- The narrowed local Fourier core is compiled; full D111 expansion
  remains outside this result.

Batch G — CRT row:
- Corrected request: erdos687-crt-row-precompile-e03-20261225-02.
- Run 51716267619; worker Leaner-03.
- FINISHED, exit 0.
- Target +CRTRow:leanArts.
- The interval residue count and absolute error <=1 operators are compiled.
- This remains an ambient interval estimate, not the D12 survivor-
  conditioned row estimate.

Batch F — first-removal ledger:
- Previous correction failed because the induction proof did not use
  the induction hypothesis in the arithmetic closure.
- Replaced the terminal omega step with an explicit three-stage calc:
  rearrange the successor removal/cardinality identity, rewrite by
  card_sdiff_add_card_eq_card, then apply the induction hypothesis.
- Updated source: b8b7e38fdfecd1df9c026a8b64396bd278a75519.
- Fresh immutable request:
  erdos687-first-removal-ledger-fix-e01-20261225-03.
- Target +FirstRemovalLedger:leanArts; worker Leaner-01.
- Request was read back. Latest request lifecycle is not yet observed.

Confirmed precompile PASS inventory:
  Batch C: FrontierPrime.Spine.Sieve.
  Batch D: D111Core (narrowed local Fourier core).
  Batch E: FRONTIER_WITNESS.Spine.Grid / DFT.
  Batch G: CRTRow.

Signal: `!` — precompile only, with new native PASS results for
D111Core and CRTRow and a fresh first-removal ledger attempt.
Signal `!!` remains withheld: no serious D12/D95/D100 proof attempt
is observed RUNNING.

Lean source delta this pass:
  FirstRemovalLedger.lean: +8 lines (explicit induction calculation).
  Main Erdős theorem spine: +0 lines.


## 42. D94 generic Gram receiver and ledger induction correction

Batch F — first-removal ledger:
- The previous build exposed a missing argument to the induction
  hypothesis: the shorter prefix must inherit nestedness by restriction.
- Source now supplies
  `fun i hi => hnested i (Nat.lt_succ_of_lt hi)`.
- Source commit: bf6352a3c125a9c798f7aff5de7f9ed924cba578.
- Fresh immutable request: erdos687-first-removal-ledger-fix-e01-20261225-04.
- Worker Leaner-01; target +FirstRemovalLedger:leanArts.
- Scheduler run 51716661279; validation PASS; compiler job QUEUED
  at latest observation. No compilation result yet.

Batch H — generic finite Gram diagonalization:
- Extracted/generalized the exact operator architecture from
  FRONTIER_PRIME/FRONTIER_PRIME/Spine/Diagonal.lean.
- Source: precompile-gram/GramDiagonal.lean (85 lines).
- Declarations:
    Erdos687Gram.form
    Erdos687Gram.Diagonal
    Erdos687Gram.Diagonal.mass_pos
    Erdos687Gram.Diagonal.expand
    Erdos687Gram.Diagonal.form_eq
- The generic theorem gives exact reciprocal mass from a finite weighted
  Gram factorization and normalized feature transform.
- This is the algebraic receiver architecture for D94 variable-density
  quadratic forms. It does not show the Erdős residue-incidence kernel
  satisfies the Gram hypotheses, and does not prove D12.
- Lean 4.33.0 / Mathlib db584cd6d46c92f209a44c0f1c829460d327499d.
- Request: erdos687-gram-diagonal-precompile-e04-20261225-01.
- Source commit: 56f999046f2cf37cbbfb1c778824fc73aa924d6d.
- Target +GramDiagonal:leanArts; worker Leaner-04.
- Scheduler run 51716721778; validation was in progress at last read.
  No compiler lifecycle state or result yet.

Confirmed precompile PASS inventory remains:
  Batch C: FrontierPrime.Spine.Sieve.
  Batch D: D111Core narrowed local Fourier core.
  Batch E: FRONTIER_WITNESS.Spine.Grid / DFT.
  Batch G: CRTRow.

Signal: `!` — Batch H submitted for precompilation; Batch F corrected
and queued.
Signal `!!` withheld: no serious D12/D95/D100 mathematical closure
attempt is observed RUNNING.

Lean source delta this turn:
  GramDiagonal.lean: +85 lines.
  FirstRemovalLedger.lean: +0 net lines (one proof line corrected).
  Main Erdős theorem spine: +0 lines.


## 43. Gram precompile source-access obstruction and reassignment

Batch H first attempt:
- Request: erdos687-gram-diagonal-precompile-e04-20261225-01.
- Run: 51716721778; assigned worker Leaner-04.
- Scheduler validation passed, but source checkout failed before Lean/Lake
  execution: GitHub returned `Repository not found` while fetching
  randogelist/attack-on-stokes at the exact source commit.
- This is a source-access/worker authorization obstruction, not a Lean
  proof failure. No compiler result exists for GramDiagonal on E-04.

Recovery:
- Kept source commit, package, and target unchanged.
- Published a fresh immutable request on worker Leaner-02:
  `erdos687-gram-diagonal-precompile-e02-20261225-02`.
- Source commit: 56f999046f2cf37cbbfb1c778824fc73aa924d6d.
- Target: +GramDiagonal:leanArts.
- Scheduler publication: b2382cfc773317abb14bc373232652a9acb8de92.
- Exact request readback succeeded.
- Run 51716877769; request validation was still in progress at last
  observation. No compiler state/result yet.

Batch F — first-removal ledger:
- Request `erdos687-first-removal-ledger-fix-e01-20261225-04`
  (source bf6352a3c125a9c798f7aff5de7f9ed924cba578) is now observed
  RUNNING on Leaner-01, after dependency preparation and cache probes.
- No terminal compiler result yet.

Signal: `!` — Gram precompile request reassigned after source-access
failure; first-removal precompile is RUNNING.
Signal `!!` withheld: Batch F is an operator precompile, not a serious
D12/D95/D100 mathematical closure attempt.

Lean source delta this pass: +0 lines.


## 44. First-removal PASS, D90 syntax repair, and serious resubmission

Batch F — first-removal ledger:
- Corrected request: erdos687-first-removal-ledger-fix-e01-20261225-04.
- Run 51716661279; worker Leaner-01.
- Native build job FINISHED, exit 0.
- The generic nested-survivor conservation identity is now compiled.
- The run's subsequent cache-inventory job was still in progress at
  the latest observation; this does not change the compiler PASS.

Batch H — generic Gram:
- Reassigned request: erdos687-gram-diagonal-precompile-e02-20261225-02.
- Run 51716877769; worker Leaner-02.
- Scheduler validation PASS; native build job IN_PROGRESS at latest
  observation. No compiler result yet.
- The prior E-04 attempt failed during source checkout before compilation;
  the E-02 retry has passed source validation.

D90 serious attempt source correction:
- Prior serious request 05 failed compilation due malformed dependent
  function field syntax in D90InitialSurvivorData:
  `(a : ℕ → ℕ), Finset ℕ` was not a function arrow.
- Corrected the fields to explicit arrows and explicit argument types:
  survivors : ∀ x, 2 ≤ x → (ℕ → ℕ) → Finset ℕ,
  with the range and small-prime avoidance fields typed explicitly.
- The D90 source remains 114 lines with exactly one `sorry`, at
  d95_d100_large_prime_budget. The finite union-bound receiver and
  D90-to-D12 transfer are fully written.
- Corrected source commit: 4a335bd5a4b1869bc1aea0304f1fd4e6dfc8db05.
- Fresh serious request: erdos687-d90-serious-attempt-e01-20261225-06.
- Package Erdos687Jacobs; target +Erdos687Jacobs:leanArts; worker E-01.
- Scheduler publication: 5f92f9315955152836b150ce15a6e6f7eeceb5ad.
- Run 51717031105; request validation job QUEUED at latest observation.
  This is a serious attempt submission, but it is NOT yet observed RUNNING.

Signal: `!` — Batch F native precompile PASS; Batch H precompile
running; D90 serious attempt corrected and queued.
Signal `!!` withheld until the exact D90 request is observed RUNNING.

Lean source delta this pass: +0 lines (D90 field syntax corrected
without changing line count; no new Lean declarations).


## 45. Batch I — exact SplitWeights Gram donor submitted

The actual project-native D94 optimizer is now submitted directly rather
than through the earlier generic Gram adapter.

Donor module:
  FRONTIER_PRIME/FRONTIER_PRIME/SplitWeights/Gram.lean

Native declarations include:
- FrontierPrime.SW.split_gram_union
- FrontierPrime.SW.splitDiagonal
- FrontierPrime.SW.split_plan_form
- FrontierPrime.SW.split_lift_total

Its exact identity is the tensor/subset Gram factorization for the
split-prime local-density model. This is a closer D94 attachment than
the generic GramDiagonal interface because it contains the actual
split-prime density kernel and its normalized optimizer.

Exact package:
  FRONTIER_PRIME

Target:
  +FRONTIER_PRIME.SplitWeights.Gram:leanArts

Worker:
  leaner-e-05

Immutable request:
  erdos687-splitweights-gram-precompile-e05-20261225-01

Source commit:
  60e450f6d4a56243c9664e1bc7a4b77c2c298162

Scheduler publication:
  b47de0de896ebb695ef784d90b4e78460cb584d7

Exact request readback:
  e37b2bedd68668c8ba6aa8e0f3c85ee3a4600b5c

State: SUBMITTED by publication acknowledgement and exact request
readback. No lifecycle observation or compiler result claimed.

The package uses the project's exact FRONTIER_PRIME Lake graph and pinned
Lean 4.33.0 foundation. This target may compile a larger native dependency
closure; no substitute generic module is used.

Mathematical limitation:
The donor's split-prime family is not yet the arbitrary prior-residue
incidence family. Its exact Gram identity supplies the intended operator
architecture, but the D94 transfer to arbitrary residue sets and the
D95/D100 aggregate Fourier discrepancy remain to be established.

Signal: `!` — exact native D94 donor precompile submitted.
Signal `!!` withheld: no serious D12/D95/D100 proof attempt is
observed RUNNING.

Lean source delta this pass: +0 lines. Request and register only.


## 46. Exact SplitWeights PASS; D90 serious attempt RUNNING; Gram tactic fix

Batch I — exact project-native SplitWeights Gram:
- Request: erdos687-splitweights-gram-precompile-e05-20261225-01.
- Run 51717278363; worker Leaner-05.
- Native build FINISHED, exit 0.
- Exact target: +FRONTIER_PRIME.SplitWeights.Gram:leanArts.
- This compiles split_gram_union, splitDiagonal, split_plan_form and
  split_lift_total with their native project dependency closure.
- It is the actual split-prime D94 optimizer donor, not the generic
  abstract Gram adapter. Transfer to arbitrary residue-incidence data
  remains unproved.

Batch H — generic Gram:
- E-02 retry run 51716877769 failed at GramDiagonal.lean:63 with
  `No goals to be solved`. The preceding `simp only [Finset.mul_sum]`
  had already closed the goal; the following redundant refine/intro/ring
  block caused the failure.
- Removed those three redundant tactic lines.
- Corrected source commit: 57327682de4a7ab61edb4a8aa6419f8780edd330
  (82 lines; previous 85).
- Fresh request: erdos687-gram-diagonal-precompile-e02-20261225-03.
- Target +GramDiagonal:leanArts; worker Leaner-02.
- Scheduler publication: 5d34be727ffa0e8bd24aef354ba3f2c3d0cfa35c.
- Publication acknowledged. No new compiler lifecycle state yet.

Batch F — first-removal ledger:
- Request 04, run 51716661279, FINISHED native build exit 0.
- Cache inventory notification also completed successfully.

D90 — serious mathematical attempt:
- Request: erdos687-d90-serious-attempt-e01-20261225-06.
- Run 51717031105; assigned worker Leaner-01.
- Request validation PASS.
- Exact native compiler job 159874554738 is OBSERVED IN_PROGRESS.
- Therefore this is the first confirmed RUNNING serious D90 attempt in
  the current sequence. The source has one explicit `sorry`, solely at
  d95_d100_large_prime_budget. This is a genuine serious attempt toward
  closure, not a proof pass and not a final theorem verification.
- Current log artifact was not available through the GitHub log reader;
  detailed diagnostics remain UNKNOWN until a matching receipt is available.

Confirmed exact donor precompile PASS inventory:
  Batch C: FrontierPrime.Spine.Sieve.
  Batch D: D111Core narrowed local Fourier core.
  Batch E: FRONTIER_WITNESS.Spine.Grid / DFT.
  Batch F: FirstRemovalLedger.
  Batch G: CRTRow.
  Batch I: FRONTIER_PRIME.SplitWeights.Gram.

Signals:
- `!!` — serious D90 mathematical attempt observed RUNNING on Leaner-01.
  The attempt isolates one remaining D95/D100 budget obligation; it is
  not a closure or kernel PASS.
- `!` — Gram precompile correction submitted; all listed PASSes remain
  scoped to their exact native modules.

Lean source delta this pass:
- GramDiagonal.lean: 85 -> 82 lines, delta -3.
- New Lean declarations: +0.
- Main D90 theorem spine: +0.
