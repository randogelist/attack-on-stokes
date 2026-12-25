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
