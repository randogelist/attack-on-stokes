# Erdős #687 — Formal status snapshot

Date: 2026-12-25
Branch: main
Target: Maier–Pomerance covering-function bound
Status class: conditional formal architecture; unconditional arithmetic proof open.

## 1. Exact target

Let
`Y(x) = sSup {y | Green46.IsCoveredByResidues x y}`.

Target:
`Y(x) = O_ε(x * log(x)^(2+ε))` for every ε > 0.

The selected upstream parent endpoint is R1.H1:
there exist C >= 0 and a constant bound
`Y(x) = O(x * log(x)^2 * (log(log(x)))^C)`.
The existing parent-to-conjecture implication is the formal bridge from
that parent endpoint to the requested target.

## 2. Formal chain currently present

### D12 input

`UniformSurvivorCertificate B` is:
for every x >= 2 and every assignment a of one forbidden residue
to each prime p <= x, there exists 1 <= n <= B(x) such that
`n % p != a(p) % p` for every p <= x.

`D12Input` additionally carries a growth exponent C >= 0 and the
R1.H1 bound `B(x) = O(x log(x)^2 (log(log(x)))^C)`.

### Conditional receiver

In `Erdos687Jacobs/Spine/ConditionalClosure.lean`:
- `notCovered_of_survivor`: D12 survivor excludes every covering
  interval of length at least B(x).
- `Y_le_D12_bound`: D12 bounds the exact supremum Y.
- `conditional_parent_of_D12`: D12 implies R1.H1.
- `conditional_maier_pomerance_of_D12`: R1.H1 implies the target.

These are explicit formal receiver declarations in source. Their exact
native build evidence must be tied to the relevant package/run before
claiming a current package PASS.

### D90 finite-union receiver

`D90Attempt.lean` contains:
- `d90_exists_avoiding_large_primes`: if the sum of large-prime
  residue-hit cardinalities is less than the initial survivor count,
  some initial survivor avoids every remaining assigned class.
- `D90LargePrimeBudget`: the aggregate occupancy inequality.
- `d12Input_of_d90`: intended conversion from initial survivor data
  plus that budget to D12Input.

Important qualification: `d12Input_of_d90` takes
`I : D90InitialSurvivorData`. This structure itself assumes the
initial survivors, range bound, small-prime avoidance and growth
estimate. No construction/proof of such an I is provided by this
module. Therefore the source does NOT reduce the whole conjecture to
one proved arithmetic estimate. It is a conditional receiver with
initial-sieve data still to construct and an aggregate budget still
to prove.

The D90 source also currently has a compile error: declarations
`d12Input_of_d90` and `d12_conditional_attempt` are written as
`theorem` but return `D12Input : Type`, not a proposition. They must
be ordinary definitions (or the carrier must be changed to Prop with
a suitable encoding) before a successful build can be claimed.

The sole explicit `sorry` in D90Attempt is
`d95_d100_large_prime_budget`. This count does not count the
unconstructed fields of `D90InitialSurvivorData` as solved.

## 3. Arithmetic endpoint register

The latest full B-Tier dossier's last explicit active WX register is
PRELEAN ROUND 13:
- D05 parent estimate.
- D12 uniform survivor-conditioned first-removal estimate.
- D15 periodic-to-short-interval transition.
- D21 shifted survivor energy/variance bound.
- D35 short-shift autocorrelation discrepancy.
- D42 weighted gcd large-sieve bound.
- D47 blockwise CRT transfer (candidate provider for D15).

The later rounds develop D43-D46, D102, D104-D111 and collision/Gram
identities. They do not update the dossier's final explicit active-WX
count beyond seven. The active-spine's shorthand “D95/D100 is the
sole WX” is the bottleneck of the newer D90 receiver, not a reconciled
replacement for the full seven-entry B-Tier register.

The intended strongest analytic core is D42/D35/D100: a uniform
weighted gcd / short-shift autocorrelation / resonant-partition
discrepancy estimate. D12 and D21 are intended consequences of a
sufficiently strong version. D05 and D15/D47 remain distinct parent
and transfer obligations unless explicitly derived from that core.

## 4. Mathematical identities developed on paper

- D43: exact finite CRT inclusion–exclusion expansion.
- D44: interval survivor count with error at most 2^ω(Q)-1.
- D45: two-point expansion with naive 4^ω(Q) error.
- D46: safe truncated CRT prefix criterion.
- D105-D109: local offset multiplicity, collision-pair budget and
  truncated normalizer comparison.
- D110: exact subset-averaged local Fourier second moment.
- D111: exact cross-prime product second-moment / assignment expansion.

These are paper-level identities/estimates in the dossier, not all
native Lean-verified. In particular, D111Core's isolated precompile
does not compile the full D111 cross-prime expansion or its resonant
partition bound.

## 5. Native precompile evidence

Confirmed successful exact targets:
- Batch C: `FrontierPrime.Spine.Sieve`, run 51713741326, exit 0.
- Batch D narrowed core: `D111Core`, run 51715821468, exit 0.
- Batch E: `FRONTIER_WITNESS.Spine.Grid/DFT`, run 51715049392, exit 0.
- Batch F: `FirstRemovalLedger`, run 51716661279, exit 0.
- Batch G: `CRTRow`, run 51716267619, exit 0.
- Batch I: `FRONTIER_PRIME.SplitWeights.Gram`, run 51717278363, exit 0.

These are donor/operator module work passes, not proof of D12 or the
Maier–Pomerance theorem. SplitWeights is the exact split-prime
specialization; transfer to arbitrary residue-incidence data remains
open. CRTRow is an ambient interval count, not the survivor-conditioned
row bound. FirstRemovalLedger proves exact conservation, not a quantitative
removal estimate.

Generic Gram Batch H:
- E-02 run 51716877769 failed at a redundant tactic after simp closed
  the goal.
- Corrected source commit 57327682de4a7ab61edb4a8aa6419f8780edd330.
- Fresh E-02 request run 51717499876 has passed validation and its
  native build is IN_PROGRESS at this snapshot. No result claimed.

## 6. Serious D90 attempt status

Request:
`erdos687-d90-serious-attempt-e01-20261225-06`
Source commit: `4a335bd5a4b1869bc1aea0304f1fd4e6dfc8db05`
Run: `51717031105`, worker Leaner-01.

It was observed RUNNING, then FINISHED with exit code 1.
Compiler diagnostics:
- `D90Attempt.lean:79`: theorem `d12Input_of_d90` has a non-Prop
  result type.
- `D90Attempt.lean:107`: theorem `d12_conditional_attempt` has a
  non-Prop result type.

The earlier source syntax errors in the survivor function fields were
fixed; the remaining two errors are declaration-kind errors.
Therefore the serious attempt is NOT currently RUNNING and has NOT
passed. The `!!` running signal is no longer active.

## 7. Exact current status

- Conditional D12-to-Maier–Pomerance receiver: source present.
- D90 finite union-bound receiver: source present; native build failed
  on two theorem/definition declaration errors.
- D90 initial survivor data: assumed as a structure, not constructed.
- D95/D100 large-prime aggregate budget: one explicit sorry; unproved.
- Full B-Tier active WX register: seven entries in the latest dossier
  update (D05,D12,D15,D21,D35,D42,D47).
- Native donor modules: six exact targets have successful build receipts.
- Generic Gram retry: RUNNING at snapshot; not yet compiled.
- Unconditional theorem: NOT PROVED.
- A-Tierability: NO.
- A-Tier / kernel verification of the full theorem: NO.

## 8. Next formal steps

1. Correct D90's two `theorem` declarations to `def` (or otherwise
   give proposition-valued statements), then rebuild the exact serious
   source.
2. Construct `D90InitialSurvivorData` from the D43-D46 truncated CRT
   prefix and prove its R1.H1 growth and small-prime avoidance fields.
3. Prove the D95/D100 aggregate occupancy estimate from the exact
   SplitWeights Gram, Fourier moment, CRT and first-removal operators.
4. Reconcile D05/D12/D15/D21/D35/D42/D47 in the B-Tier register by
   complete derivations; do not silently relabel seven WX as one.
5. Submit a serious attempt only when its source contains all required
   constructions and the remaining estimate without placeholder admissions.

## 9. Lean source delta for this status record

Lean source delta: +0 lines.
This file is a status document; it changes no theorem source, proof,
worker request, branch goal, or evidence classification.


## Update — D112 and D90 source correction (2026-12-25)

### Generic D94 identity

The B-Tier dossier now contains D112, an exact generic variable-density
Gram factorization on a finite downward-closed squarefree support:
[
K(d,e)=prod_{qin dcup e}g_q
=sum_{rsubseteq dcap e}
left(prod_{qin r}g_q(1-g_q)ight)
left(prod_{qin(dcup e)\setminus r}g_qight).
]
It yields the quadratic sum-of-squares representation and, by Möbius
inversion plus Cauchy, the exact finite-dimensional optimizer
[
Q(w)geqleft(sum_{rin D}prod_{qmid r}
rac{g_q}{1-g_q}ight)^{-1}.
]
This is AX on paper, not yet a new Lean theorem. The exact
SplitWeights specialization has native PASS evidence already recorded.

### D90 nomenclature correction

The previous Lean D90Attempt was a finite first-moment union-bound
receiver, not the B-Tier D90 fixed-window high-moment receiver.
Its declarations have been renamed D90UnionBound* to prevent the
two proof routes from being conflated.

The initial survivor family is now fixed exactly as
[
S_{x,a}={1leq nleq B(x):
 n
otequiv a_ppmod p	ext{ for every }pleq z(x)}.
]
It is no longer an arbitrary input family that could encode avoidance
of the remaining large primes. The two declarations returning the
type-valued D12Input have been changed from theorem to def.

Updated source:
- Erdos687Jacobs/Spine/D90Attempt.lean
- source commit 8cbfd4f5004430367484c019cbe082fdab48ddb7
- 115 lines; one sorry remains.
- no compilation submitted or observed for this revision.

The D90UnionBoundBudget remains an unproved candidate sufficient
first-moment estimate and is not identified with the B-Tier D90
fixed-window high-moment endpoint. The actual B-Tier D90 route still
requires a uniform upper bound for
[
sum_{Ain {J_pchoose r}}|G_{p,A}|
]
strong enough to control the maximal complete-window fiber, uniformly
in p, A and all prior residue labels.

### Current evidence after this update

- Exact compiled donor operators remain six: FrontierPrime Selberg,
  D111Core, FrontierWitness DFT, FirstRemovalLedger, CRTRow,
  SplitWeights Gram.
- Generic GramDiagonal retry had a source-level No goals to be solved
  failure; a corrected E-02 request was published. No result is asserted
  here.
- The previous serious D90 attempt failed compilation. The corrected
  D90 source revision above has not been submitted.
- D112 is paper-level AX; it does not close D97/D98/D100 row discrepancy.

### Status

- Active primitive arithmetic WX: D82/D95-D100 aggregate optimized
  row-discrepancy / prime-remainder bound.
- D88 fixed-window transposition: AX.
- D90 high-moment receiver: specified; quantitative provider open.
- D112 generic Gram optimizer: AX on paper.
- Unconditional Erdős #687: not proved.
- A-Tierability: NO.
- Lean source delta in this update: +1 line in D90Attempt; no other
  theorem source changed.


## Pre-Lean update — D113/D114 (2026-12-25)

D113 now writes the exact Selberg upper-bound receiver for each
transposed offset fiber:
  |G_{p,A}| <= p Q_A(λ) + E_{p,A}(λ),
where Q_A is the local-density Gram form and E is the weighted D97
prefix-discrepancy remainder. D112 supplies the exact optimizer for
Q_A, with minimum 1/G_A.

D114 corrects the overly broad D111 resonance warning. For CRT
idempotents c_q, the frequency modulo q depends only on the q-coordinate.
The exact zero-frequency assignment count in the second moment is
  ∏_{q|l,q∤h} E_q(A) * ∏_{q|l,q|h}|A|²,
where E_q(A)=Σ_b |A∩(b+qZ)|².
For q>diam(A), E_q(A)=|A|; no cross-prime cancellation creates extra
exact zero modes.

This reduces D100 to:
- weighted exceptional-small-prime collision product;
- uniform nonzero additive prime-character sums under CX_DirichletGRH;
- total summation over optimal coefficients and Fourier frequencies.

The required GRH prime-character estimate and its complete modulus-
weighted summation have not been proved here. D95/D100 remains WX.
No Lean source, root import, or worker request changed.
Lean source delta: +0.


## Pre-Lean round 50 — D116

For squarefree l=∏q and offset set A of size r, define
E_q(A)=Σ_{b mod q}|A∩(b+qZ)|².
Using D114's CRT-coordinate resonance classification and counting
frequencies h by the exact set S_h={q:q|h}, we obtain
  Σ_{h mod l}R_h(A,l)
    =∏_{q|l}((q-1)E_q(A)+r²).
The h=0 term is r^(2ω(l)); hence
  Σ_{1≤h<l}R_h(A,l)
    =∏_{q|l}((q-1)E_q(A)+r²)-r^(2ω(l)).
After normalization by l*r^(2ω(l)), the resonant proportion is
  ∏_{q|l}[((q-1)/q)E_q(A)/r²+1/q]-1/l.
For q>diam(A), E_q(A)=r and the local factor is (q+r-1)/(qr).

D116 is an exact AX identity. It handles all exact zero modes across
the Fourier-frequency range. It does not yet incorporate optimal
Selberg coefficients or D97 Fourier weights, and does not estimate
nonzero prime-character sums. D95/D100 remains WX.
Lean source delta: +0. No Lean compilation or kernel check.


## Pre-Lean rounds 52–54 — D118-D120

D118: On full Boolean support the D112 optimizer is λ_d=μ(d), and
the lcm coefficient α_l=Σ_{lcm(d,e)=l}λ_dλ_e factors coordinatewise
to μ(l). This gives |α_l|=1 but full support has excessive maximum
modulus if all primes through the sieve cutoff are included.

D119 removes that tradeoff for truncated support. D96 gives
|λ_d|≤∏_{q|d}(1-g_q)^(-1). Therefore
|α_l|≤W(l)=∏_{q|l}(1+(1-g_q)^(-1))².
If d,e≤Z then lcm(d,e)≤Z². This is an exact multiplicative
majorant on the actual truncated coefficient support.

D120 applies Rankin with X=Z² and σ=1+1/log X:
  Σ_{l≤X}∏_{q|l}w_qF_q
    ≤X^σ∏_{q≤X}(1+w_qF_q/q^σ)
    ≪X C(r)(log X)^9,
where C(r) is an explicit finite small-prime factor bounded crudely
by exp(O(r log r)). For q>2r, w_q≤9; for q>max(2r,diam(A)),
w_qF_q≤27/(2r).

These are exact coefficient and zero-resonance majorants. They do
not yet include D97's inverse-sine Fourier multiplier, the nonzero
prime-character sums, or the full p,A summation. The C(r) cost has
not been shown to fit the survivor margin. D95/D100 remains WX.
No Lean source delta or compile request.


## Pre-Lean rounds 58–59 — D124/D125

D124 refines D123 by identifying the exceptional small-prime support
E_A={q≤K prime:q divides some k∈A}. Every nonzero exceptional
frequency h=Qt has a divisor d=∏_{q|L,q∤t}q supported on E_A and
dividing the product of offsets. Summing the harmonic prefix envelope
over reduced residues modulo d gives
  C*r^ω(Q)/Q*log(2K^r)*
    ∏_{q∈E_A∩L}(1+r/q)*
    ∏_{q∈L\\E_A}(r/q).

D125 averages this over uniform r-subsets A⊂[1,K], K≥2r².
A union bound over assignments of primes q|S to r selected offsets
gives P(S⊂E_A)≤2r^ω(S)/S. Euler expansion then yields
  E_A ∏_{q∈E_A}(1+r/q)≤exp(O(r)),
and the complementary product is also exp(O(r)). Hence the averaged
zero-mode prefix contribution is at most exp(O(r))log(2K^r),
with the factor r^ω(Q)/Q available as extra saving.

This is AX on paper for the unweighted uniform A-average. It does not
yet handle the A-dependent D112 optimal coefficients/D90 moment
weights, the full l-sum, or nonzero prime-character sums. D95/D100
remains WX. No Lean source or compilation changed.
Lean source delta: +0.


## Correction and update — D127/D128

The earlier D127 pure square-root bound for additive prime sums omitted
the principal multiplicative character and is withdrawn.

For squarefree m and (a,m)=1, the principal coefficient in the
character expansion of e_m(au) on (Z/mZ)^× is μ(m)/φ(m). Thus
  Σ_{P<p≤2P}e_m(ap)
   = μ(m)/φ(m) * #{P<p≤2P:p∤m}
     + O(√(Pφ(m))log²(2mP)+ω(m)),
conditional on Dirichlet GRH for nonprincipal characters.
For a nonzero frequency t modulo squarefree l, reduce to
m=l/gcd(t,l), a=t/gcd(t,l).

The complete D100 decomposition is now:
- exact zero additive p-frequency: D122-D126;
- Ramanujan principal main term: weighted signed aggregate still open;
- nonprincipal GRH error: per-frequency estimate available
  conditionally, complete weighted summation still open.

D127's pure bound is not used as evidence. D128 is the corrected
conditional interface. D95/D100 remains WX.
Lean source delta: +0. No precompile or serious worker request.


## Pre-Lean rounds 67–70 — D133-D136

D133 gives a uniform principal-character mean bound for the actual
moving CRT tuple. For a tuple K mod l with gcd(K,l)=g and L=l/g,
the p-average is a reduced-residue count in t consecutive integers
modulo L. Inclusion-exclusion yields discrepancy at most
2*2^ω(L)/φ(L). Summing over tuples gives
  |PrincipalMean_l(A,a,s)|
   ≤2∏_{q|l}[m_q+(ν_q-m_q)2/(q-1)].

D134 averages the local product over uniform r-subsets A⊂[1,K].
D125's divisibility assignment estimate gives an exp(O(r)) average.
With D126's uniform optimizer coefficient majorant and Rankin:
  E_A Σ_{l≤X}|α_l(A)|*|PrincipalMean_l|
    ≤ C X exp(O(r))(log(2X))^9.
This controls the weighted principal contribution before outer
prime-block and moment normalization.

D135 uses multiplicative-character Parseval on the combined CRT
tuple function. Its exact coefficient L2 mass is
  ∏_{q|l}V_q(h,A),
where V_q=ν_q² for q|h and V_q=ν_q(q-ν_q)/(q-1) otherwise.
Under CX_DirichletGRH, this yields a per-frequency nonprincipal
bound with factor √(Pφ(l)) times the local square-root product.
D136 Rankin-sums that product:
  Σ_{l≤X}W_r(l)H_l(A)
    ≪X exp(O(r))(log(2X))^(C√r).
But the resulting complete bound after individual-modulus GRH and
absolute l-summation is ≪√P X^(3/2) times logarithmic factors,
which is not small at X≈P. A mean-value large sieve over moduli or
a shorter-modulus decomposition is still needed.

Classification: D133-D134 AX on paper for the principal mean;
D135-D136 conditional AX estimates, insufficient scale. D95/D100
remains WX. No Lean source change or worker submission.
Lean source delta: +0.


## Pre-Lean rounds 71–73 — D137/D138 and Batch J

D137 combines all additive frequencies before multiplicative-character
expansion. Define G(u) as the number of CRT offset tuples whose
translated residue lies in the prefix interval. Its character
expansion has principal coefficient E_u G(u), controlled by D133-D134,
and exact nonprincipal coefficient energy
  Σ_{χ≠χ0}|Cχ|²=Var_{u∈U_l}(G(u)).
This preserves cancellation between additive frequencies before
applying GRH.

D138 writes E G² as an exact pair-incidence sum over CRT tuples.
Pairs are stratified by g=gcd(k-k',l), with multiplicity
  ∏_{q|g}ν_q(A)∏_{q|l/g}ν_q(A)(ν_q(A)-1).
The reduced-residue difference orbit is explicit; the simultaneous
absolute-position interval condition remains the open global kernel.

Batch J extracts the project-native finite Dirichlet packet Parseval
operator from
sieg-und-heil/MasterPackage/ConditionalDirichletEnergy_uncompiled.lean.
The isolated target is +Erdos687CharacterParseval:leanArts, worker E-01,
request erdos687-character-parseval-precompile-e01-20261225-01.
Source commit 9e73d78a7e555eebeaccfb1ca5da88d36d3cbb36; scheduler
publication cd1ccf25e447849605649b05d162a3ce6033eea6.
The request is publication-acknowledged only; no worker lifecycle
state or compiler receipt claimed.

Lean source delta: +98 lines (97-line Parseval module + 1 root).
No main theorem spine change. D95/D100 remains WX.


## Pre-Lean round 74 — D139 and Batch J retry

D139 gives the exact local orbit kernel for the pair incidence in D138.
For local residues x=k mod q, y=k' mod q, the pair
(a_q-u_qx,a_q-u_qy), u_q∈F_q^×, lies on an explicit affine line.
The four cases x=y=0, x=0, y=0, and xy≠0 have exact multiplicities
q−1 or 1. CRT multiplies these local orbit indicators, leaving only
the global interval-square count. D139 is AX exact; the uniform
interval-square incidence bound remains WX.

Batch J first attempt failed at a broad simp_rw (simp made no
progress). The source now uses an explicit MulChar.star_apply'
and inv_apply_eq_inv' rewrite. Corrected request
erdos687-character-parseval-precompile-e01-20261225-02 is published
on Leaner-01. Run 51720917185: validation PASS, native build
IN_PROGRESS. No compile PASS yet.

Lean source delta this round: +0 lines in this round (the +98-line
Parseval source was created in the previous round). D139 is paper only.
D95/D100 remains WX.


## PAP-687 freeze and downstream Lean chain (2026-12-25)

PAP-687 is frozen in its directly sufficient occupancy form:
for every x≥2 and arbitrary assignment of one forbidden residue
a(p) modulo each prime p≤x, define the exact small-prime sifted set
S_{x,a}⊂[1,B(x)] using p≤z(x). Require
  Σ_{z(x)<p≤x} |{n∈S_{x,a}:n≡a(p) mod p}| < |S_{x,a}|,
uniformly in x and a, with z(x)≤x and
B(x)=O(x log²x (loglog x)^C), C≥0.

Important precision: the earlier variance formulation for
G_{l,A,a,s} is a candidate route toward PAP-687, not the frozen
definition itself. No variance-to-occupancy implication is assumed
without a separate proof.

Lean source changes:
- D90Attempt.lean now defines structure Spine.PAP687 containing
  D90UnionBoundInput and the explicit D90UnionBoundBudget.
- The previous admitted theorem d90_unionBound_budget (sorry) was
  removed. D90Attempt now has zero sorry occurrences.
- d12Input_of_unionBoundBudget constructs D12Input by the finite
  union-bound argument.
- d12Input_of_PAP687 and conditional_maier_pomerance_of_PAP687
  provide the frozen interface receiver.
- Package root theorem:
  Erdos687Jacobs.ERDOS687_PAP687_CONDITIONAL_CLOSURE.

Formal chain:
  PAP687
    -> D12Input
    -> LeftToSolve.ERDOS687_R1_H1
    -> LeftToSolve.ERDOS687_MAIER_POMERANCE.

This is conditional on PAP-687. PAP itself is not an axiom, not
proved, and not hidden in a sorry.

Frozen specification:
  Erdos687Jacobs/ERDOS687_PAP_FROZEN.md
Source commit containing the frozen spec and Lean root:
  d406d13ee818feebae38580e21d7377933ffb484

Native build request:
  erdos687-pap-chain-lean-e01-20261225-01
  package Erdos687Jacobs
  target +Erdos687Jacobs:leanArts
  worker leaner-e-01
  scheduler publication c05a05ea7c8260ebf917c6af71dc59f671c9915a
  exact request readback succeeded.
  No matching workflow lifecycle/worker receipt was returned at
  the time of this status update; build state remains UNKNOWN.

Lean source delta for PAP freeze:
  D90Attempt.lean: 115 -> 122 lines (+7 net; removed one sorry theorem).
  Erdos687Jacobs.lean: 30 -> 40 lines (+10).
  Total: +17 Lean lines.
  PAP markdown specification: +85 lines (not Lean).


## Conditional closure readiness — dedicated PAP target

A dedicated minimal Lean module has been added:
  Erdos687Jacobs/Spine/PAPClosure.lean
It imports D90Attempt and exports
  Spine.PAP687_conditional_closure :
    Spine.PAP687 → LeftToSolve.ERDOS687_MAIER_POMERANCE.

This isolates the desired conditional chain from unrelated imports
such as D111Attempt in the package umbrella root. The exact target is
  +Erdos687Jacobs.Spine.PAPClosure:leanArts
under package Erdos687Jacobs.

Fresh immutable request:
  erdos687-pap-conditional-closure-e01-20261225-02
Source commit:
  648cf84fcfb87af0e4d7d1787995587a4cee0aa3
Scheduler publication:
  1cff5d25493b8f52287bd1fa11d30060a1e85757
Exact request was published. No matching workflow lifecycle was
returned at first status lookup; native state is UNKNOWN.

The downstream conditional theorem is now fully represented in source
with no sorry in PAPClosure, D90Attempt, or ConditionalClosure.
This is source readiness, not yet native build verification.
PAP-687 remains the explicit unproved arithmetic hypothesis.

Lean source delta since PAP freeze:
  PAPClosure.lean: +15 lines.
  Earlier PAP freeze: +17 lines total (D90Attempt +7, package root +10).
  Current PAP-specific cumulative delta: +32 lines.


## Native CI result — PAP conditional closure PASS

Request: erdos687-pap-conditional-closure-e01-20261225-02
Workflow run: 51721848815, attempt 1
Worker: Leaner-01
Package: Erdos687Jacobs
Target: +Erdos687Jacobs.Spine.PAPClosure:leanArts
Exact source commit: 648cf84fcfb87af0e4d7d1787995587a4cee0aa3

Observed job: 159890227798 — completed, success.
Native receipt:
  phase=build
  exit_code=0
  request_id matches the immutable request
  source_commit matches the immutable request
  target matches the immutable request
Log: Build completed successfully (8711 jobs).
Cache inventory job 159891127656 also completed successfully.

Conclusion:
- The dedicated PAPClosure module and its imported downstream dependency
  chain are now native Lean build-verified at the exact source commit.
- This verifies the conditional theorem PAP687 -> Maier-Pomerance.
- It does not prove PAP687, does not verify the unrelated entire
  package umbrella target, and is not final theorem certification.
- PAP687 remains the single explicit unproved arithmetic hypothesis.

No Lean source delta in this status update.
