# MO-428490 — Native donor precompile

Date: 2026-12-25
Classification: PRECOMPILE_ONLY
Target theorem submission: NOT INCLUDED
Proof candidates: NOT INCLUDED
Lean toolchain: leanprover/lean4:v4.33.0

## Exact source binding

Repository: randogelist/attack-on-stokes
Branch: main
Source commit: 77f584b93369fa606eb83c2adc2fb6d337da718d
Package directory: Irrationality-operator
Lake target: +NativeImports.MO428490:leanArts
Assigned worker: leaner-e-04

The package's NativeMathlib433 dependency is the exact path dependency
../LeanCutout/NativeMathlib/Mathlib433 recorded in the source commit's
lake-manifest.json. The package uses Lean 4.33.0.

## Precompile module

Source:
  NativeImports/MO428490.lean

This module contains imports and #check commands only. It imports no
MO-428490 candidate proof files and introduces no theorem declarations.
Building this named module is intended to elaborate the import closure and
retain compatible compiled imports on the native E cache.

## Native operators attached

### Chebyshev polynomial trace
- Polynomial.Chebyshev.C_add_two
- Polynomial.Chebyshev.S_add_two
- Polynomial.Chebyshev.S_eq
- Polynomial.Chebyshev.C_eq_S_sub_X_mul_S
- Polynomial.Chebyshev.C_mul_C
- Polynomial.Chebyshev.C_mul

### Lucas–Lehmer / Lucas primality
- LucasLehmer.lucas_lehmer_sufficiency
- LucasLehmer.lucas_lehmer_necessity
- LucasLehmer.order_ω
- LucasLehmer.order_ineq
- lucas_primality
- reverse_lucas_primality
- lucas_primality_iff

### Finite-field Frobenius / order
- FiniteField.frobeniusAlgHom
- FiniteField.coe_frobeniusAlgHom
- FiniteField.frobeniusAlgEquivOfAlgebraic
- FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic
- orderOf_dvd_iff_pow_eq_one

### Quadratic character / extension degree
- legendreSym.eq_one_iff
- legendreSym.eq_neg_one_iff
- legendreSym.eq_zero_iff
- IntermediateField.adjoin.finrank
- IntermediateField.finrank_adjoin_simple_eq_one_iff
- minpoly.degree_dvd

## Evidence requirements

A successful native work pass must bind the exact source commit, package,
target and worker, and report exit code 0. It is a donor precompile only:
- it does not compile or verify the MO-428490 candidate proof files;
- it does not establish any E endpoint or discharge a WX;
- it is not final certification, database admission or publication;
- it does not alter the active theorem target or the four-WX count.

The CI workflow explicitly retains native compiled files on E. Do not
upload GitHub workflow artifacts or remote caches. Do not poll CI. If no
request-bound terminal observation is available, the worker result remains
UNKNOWN.

## Current status

Prepared and registered in the opt-in NativeImports library.
Native worker request: SUBMITTED; see Scheduler binding below.
Native worker queue/run state: UNKNOWN (no polling performed).
Native build result: UNKNOWN.
Cache receipt: UNKNOWN.


## Scheduler binding

Request ID:
  mo428490-native-precompile-e04-20261225-01
Scheduler repository:
  randogelist/test
Scheduler branch:
  main
Request file:
  requests/mo428490-native-precompile-e04-20261225-01.json
Publication acknowledgement commit:
  e862b16f383754cb9a7305f0a9cfda00cbd652d4

State:
  SUBMITTED (immutable request publication acknowledged)
  QUEUED: UNKNOWN
  RUNNING: UNKNOWN
  FINISHED: UNKNOWN
  native exit code: UNKNOWN
  cache receipt: UNKNOWN

No CI/GitHub polling or status read was performed. The request is
donor-only and targets no MO-428490 proof candidate.


## Corrected source binding — immutable replacement request

Static preflight found the first request was bound to source commit
77f584b93369fa606eb83c2adc2fb6d337da718d, which preceded the Lake
configuration commit registering NativeImports.MO428490. The requested
Lake target therefore was not guaranteed to exist at the first request's
pinned source revision. The first request is superseded; it was not edited.

Corrected source commit:
  80de6483ea185d4c2becc7d1d04912aa0a74aa95
At that exact commit, read-back confirmed:
  Irrationality-operator/lakefile.toml contains NativeImports.MO428490
  Irrationality-operator/NativeImports/MO428490.lean exists
  Irrationality-operator/lean-toolchain = leanprover/lean4:v4.33.0
  Irrationality-operator/lake-manifest.json pins NativeMathlib433 path dependency

Replacement request:
  mo428490-native-precompile-e04-20261225-02
  requests/mo428490-native-precompile-e04-20261225-02.json
  publication acknowledgement commit 047295cd5666a071a5c6ddec4c75f8f4e34963f7
  exact package Irrationality-operator
  exact target +NativeImports.MO428490:leanArts
  exact worker leaner-e-04

State:
  first request: SUPERSEDED_BY_CORRECTED_SOURCE_BINDING
  replacement: SUBMITTED (publication acknowledgement read-back verified)
  QUEUED/RUNNING/FINISHED: UNKNOWN
  native exit code/cache receipt: UNKNOWN

No CI/GitHub polling or status read was performed. The repair fixes
the source/target binding defect; it does not claim that the scheduler
or native worker has completed the precompile.


## One-shot static CI preflight — 2026-12-25

Inspected the current Test main CI contract, unified-leaner workflow,
request planner, and native build controller. Also read back the exact
replacement request and its pinned source files.

Checks:
- Request has exactly the five required string fields.
- Worker leaner-e-04 is accepted by the planner worker expression.
- Package path Irrationality-operator is a valid source-relative package.
- Target +NativeImports.MO428490:leanArts matches the named-target grammar.
- The exact source commit contains the target registration in lakefile.toml.
- The exact source commit contains NativeImports/MO428490.lean.
- The package toolchain is Lean 4.33.0.
- The package manifest pins the NativeMathlib433 path dependency.
- Every #check identifier in the import-only module was located in the
  pinned native source declarations inspected for this preflight.
- Workflow push trigger and controller route are compatible with an
  immutable request added to Test main.

No further static CI defect found. No workflow/source mutation or
additional request was necessary. No status/polling operation was made.
No authenticated local diagnostic reader is exposed in this session, so
whether the scheduler is queued, a worker is stuck, or the precompile
has finished remains UNKNOWN. Do not restart, duplicate, or cancel.

Classification remains PRECOMPILE_ONLY (!). Lean source line delta is
unchanged by this CI inspection.


## Expanded native operator precompile — request #03

The import-only module was expanded with additional native operators and
source-bound declarations, then pinned to:
  94beb816c089eefe50a7adcfd254be19688bfa3d

Additional attachments include:
- Chebyshev C/S initial values, backward recurrences and subtraction recurrences;
- Lucas–Lehmer quadratic algebra X, multiplication coordinates, cardinality,
  reciprocal units, exact powers and order bounds;
- finite-field extension Frobenius iterates and extension-degree/cardinality;
- Legendre Euler criterion, square/nonsquare and character identities;
- simple-extension power basis, finrank and minimal-polynomial degree.

The exact module was read back at the pinned commit. Its 52 #check names
were matched against the inspected native source declarations. This is
static declaration/source matching, not Lean elaboration.

Immutable replacement/expansion request:
  request ID mo428490-native-precompile-e04-20261225-03
  Test request file requests/mo428490-native-precompile-e04-20261225-03.json
  publication acknowledgement commit f22cf71dcbc5e6d15b85d1bc33af6b12ee967b01
  exact source commit 94beb816c089eefe50a7adcfd254be19688bfa3d
  package Irrationality-operator
  target +NativeImports.MO428490:leanArts
  worker leaner-e-04

Request read-back confirmed all five fields. State is SUBMITTED only.
QUEUED/RUNNING/FINISHED, native exit and cache receipt are UNKNOWN.
Request #03 expands the donor precompile only; it imports no proof
candidate and does not change any WX status.


## Fibonacci / prime-field torsion donor expansion — request #04

Expanded NativeImports/MO428490.lean with:
  Nat.fib_zero
  Nat.fib_one
  Nat.fib_add_two
  Nat.fib_two_mul
  Nat.fib_two_mul_add_one
  Nat.fib_two_mul_add_two
  Nat.fib_gcd
  Nat.isStrongDvdSequence_fib
  Nat.isDvdSequence_fib
  Nat.fib_coprime_fib_succ
  ZMod.rootsOfUnity_eq_top

Mathematical attachment:
- c=3 Lucas-U terms are Nat.fib (2*n), so fib_gcd and
  isStrongDvdSequence_fib are direct donors for WX1/WX2 factor gcd work.
- Fibonacci doubling identities support exact index/factor transformations.
- rootsOfUnity_eq_top supplies the full q−1 root-of-unity subgroup in
  prime fields for the split-order branch.

Static source validation found every new #check declaration in the pinned
native source files. This is not a Lean compile result.

New immutable request:
  mo428490-native-precompile-e04-20261225-04
  source commit a4b4e9bdded7fe611117cd3f4fd8ae02f0aad5b7
  package Irrationality-operator
  target +NativeImports.MO428490:leanArts
  worker leaner-e-04
  scheduler publication acknowledgement 9ff69e3909b1ad9b62de5df4b23970b830240816

Read-back verification of request fields is pending this document update.
State is SUBMITTED after publication only; worker lifecycle and cache receipt
remain UNKNOWN. This remains PRECOMPILE_ONLY.


## Pell / c=4 Lucas-U donor expansion — request #05

Expanded NativeImports/MO428490.lean with the native Pell recurrence
for parameter a=2. Its y-coordinate sequence has:
  yn(0)=0
  yn(1)=1
  yn(n+2)=4*yn(n+1)-yn(n)
which matches the c=4 Lucas-U recurrence U_n(4).

Attached declarations:
  Pell.pell
  Pell.xn
  Pell.yn
  Pell.yn_zero
  Pell.yn_one
  Pell.yn_succ
  Pell.yn_add
  Pell.yz_sub
  Pell.yn_succ_succ
  Pell.xy_coprime
  Pell.y_dvd_iff
  Pell.y_mul_dvd
  Pell.dvd_of_ysq_dvd
  Pell.yn_modEq_two

In particular, y_dvd_iff gives exact divisibility detection by indices,
and yn_add / yz_sub give addition and subtraction identities. These
are strong inputs for deriving the c=4 gcd/valuation structure. Do not
mislabel y_dvd_iff alone as the full strong-divisibility gcd theorem.

Static source check: every added #check name was found in the pinned
PellMatiyasevic source.

Immutable request:
  mo428490-native-precompile-e04-20261225-05
  source commit 97b72fbd8e3229da7a4452a9a1c3a2983bbe3ce6
  package Irrationality-operator
  target +NativeImports.MO428490:leanArts
  worker leaner-e-04
  scheduler publication acknowledgement ff90e1f34d7d3387e93391389987ddbcffdbdc81

Request read-back and execution state are recorded separately. This
remains PRECOMPILE_ONLY; it does not compile candidate proof files.


## Prime-power / valuation donor expansion — request #06

Expanded NativeImports/MO428490.lean with the native factorization and
valuation interfaces needed for exact q^e allocation:
  Nat.factorization_gcd
  Nat.factorization_mul
  Nat.factorization_pow
  Nat.factorization_prime_le_iff_dvd
  Nat.prod_factorization_pow_eq_self
  padicValNat_dvd_iff_le
  padicValNat.mul
  padicValNat.prime_pow
  padicValNat.div_pow
  Nat.Prime.dvd_of_dvd_pow
  Nat.minFac_prime
  Nat.minFac_dvd
  Nat.minFac_le_of_dvd

These operators allow us to express N|U_A*U_B prime-by-prime, compare
the exact exponents v_q(N), v_q(U_A), v_q(U_B), and select a least
prime divisor for composite-exclusion arguments. They do not themselves
prove that the Lucas factors are coprime or exclude composite N.

Static source inspection also corrected the two Lucas-Lehmer declarations
to their actual root namespace:
  lucas_lehmer_sufficiency
  lucas_lehmer_necessity
rather than the incorrect LucasLehmer-qualified names.

Immutable request:
  mo428490-native-precompile-e04-20261225-06
  source commit 8a3e2f7d442ec013f40455817a89de209a37063f
  package Irrationality-operator
  target +NativeImports.MO428490:leanArts
  worker leaner-e-04
  publication acknowledgement 98226e6f1f0f2475fda2510ad750072e5b467d29
  request read-back SHA f5e10222ed270ceb35e63f0142797ffbcc89f15e

Request read-back verifies all five fields. State SUBMITTED only.
QUEUED/RUNNING/FINISHED, native exit and cache receipt UNKNOWN.
PRECOMPILE_ONLY; no candidate proof file is included.


## Coprime factorization / Pell subtraction donor expansion — request #07

Added native #checks for:
  Pell.yz_succ_succ
  Pell.yz_sub
  Pell.y_mul_dvd
  Nat.factorization_lcm
  Nat.factorization_div
  Nat.factorization_mul_apply_of_coprime
  Nat.factorization_eq_of_coprime_left
  Nat.factorization_eq_of_coprime_right
  Nat.Prime.pow_dvd_iff_le_factorization
  padicValNat_mul_pow_left
  padicValNat_mul_pow_right

The Pell subtraction identity gives the c=4 recurrence's index-difference
control. The factorization APIs give exact prime-exponent decomposition
for coprime Lucas factors. The p-adic multiplication theorems make the
prime-power split explicit. This is donor preparation, not a proof of
coprimality or composite exclusion.

Immutable request:
  mo428490-native-precompile-e04-20261225-07
  source commit 16e8d0a7135995f78ff398dda806066ae52e92c4
  package Irrationality-operator
  target +NativeImports.MO428490:leanArts
  worker leaner-e-04
  publication acknowledgement 775ea7e87baf51916ca1f1621df7e5e04030e123
  request read-back SHA 45c8d8131f7bb565b9f0e545444fd56da4d4ce37

Read-back verifies all five request fields. State SUBMITTED only.
QUEUED/RUNNING/FINISHED, native exit and cache receipt UNKNOWN.
PRECOMPILE_ONLY; no proof candidate is imported.


## Namespace correction and Pell/Lucas pre-Lean bridge — request #08

Static source inspection found the Lucas–Lehmer quadratic algebra
identifiers ω, ωb, ω_mul_ωb, ωb_mul_ω, ωUnit, ωUnit_coe,
ω_pow_eq_neg_one and ω_pow_eq_one are declared inside namespace
LucasLehmer.X, not directly inside LucasLehmer. NativeImports/MO428490.lean
was corrected to use the exact namespace. Duplicate Pell #checks were
removed.

Replacement request:
  mo428490-native-precompile-e04-20261225-08
  source commit 7acb30a6ce79f7976bf830641ac7428b3e6f26c0
  package Irrationality-operator
  target +NativeImports.MO428490:leanArts
  worker leaner-e-04
  publication acknowledgement d613635c47f6f8ad17c3dff0cbfe3f0ff09041fd
  request read-back SHA 1380f82dc9521bf41bd111d158e4aed42907a344

Read-back verifies all five fields. State SUBMITTED only; worker lifecycle,
native exit and cache receipt UNKNOWN.

A separate proof-source candidate was prepared:
  CHEBYSHEV_LUCAS_LEHMER/MO428490_Prelean_Pell.lean
It identifies the c=4 Lucas-U recurrence with Pell.yn at parameter a=2
and proves:
  U4(gcd(m,n)) | gcd(U4(m),U4(n)).
This is only the easy divisibility direction. The reverse divisibility,
needed for a full strong-divisibility identity, remains open. The source
is not imported into the donor-only precompile module and has not been
compiled.

Line accounting (six tracked Lean source files):
  Layer0 39
  Layer1 226
  Arithmetic 254
  QuadraticUnit 288
  Pell bridge 60
  NativeImports 147
  total 1014
Baseline 526 lines; net +488 Lean lines.
Compared with the preceding 955-line snapshot, the Pell bridge adds
60 lines and namespace cleanup removes one duplicate Pell check line:
net +59 Lean lines.


## Euclidean gcd / coprime cancellation donor expansion — request #09

Expanded NativeImports/MO428490.lean with:
  Nat.gcd.induction
  Nat.gcd_rec
  Nat.gcd_dvd_left
  Nat.gcd_dvd_right
  Nat.dvd_gcd
  Nat.Coprime.coprime_dvd_left
  Nat.Coprime.coprime_dvd_right
  Nat.Coprime.dvd_of_dvd_mul_left
  Nat.Coprime.dvd_of_dvd_mul_right
  Nat.gcd_sub_self_left
  Nat.gcd_self_sub_left
  Pell.xn_add

These are the missing structural donors for completing the c=4 strong
divisibility theorem. The Euclidean gcd induction reduces the index pair
(n,m) to (n % m,m). Pell.yn_add and Pell.xn_add express the recurrence
at that Euclidean decomposition. Pell.y_mul_dvd and Pell.xy_coprime
supply the coprime multiplier needed to cancel the X-coordinate. The
Nat.Coprime divisibility lemmas convert that into exact equality of the
two numerical gcds. This is a proof route, not a closed theorem yet.

Native source inspection confirmed the named gcd/coprime declarations in
Data/Nat/GCD/Basic and RingTheory/Coprime/Basic, and Pell.xn_add in
PellMatiyasevic. Nat.gcd.induction is already used by native Mathlib
code in Dynamics/PeriodicPts/Defs.

Immutable precompile request:
  mo428490-native-precompile-e04-20261225-09
  source commit 38ff4ca162b2d16f3488ed3301f16baea9606758
  package Irrationality-operator
  target +NativeImports.MO428490:leanArts
  worker leaner-e-04
  Test request file requests/mo428490-native-precompile-e04-20261225-09.json
  publication acknowledgement 360bb925c01165c6fb713e4aee643d8b20f52e2d
  request read-back SHA 35a26f48c137a252be5eaa0488cdd0339b5f64d5

Read-back verifies all five fields. State SUBMITTED only.
QUEUED/RUNNING/FINISHED, native exit and cache receipt UNKNOWN.
PRECOMPILE_ONLY; no candidate proof file is included.

Updated line accounting (six tracked Lean source files):
  Layer0 39
  Layer1 226
  Arithmetic 254
  QuadraticUnit 288
  Pell bridge 60
  NativeImports 164
  total 1031
Baseline 526 lines; net +505 Lean lines.
The #09 donor expansion added 17 lines over the prior 147-line
NativeImports version (+17 total and +17 delta).

No serious proof attempt is running; classification remains !.


## Euclidean Pell reduction — source extension after precompile #09

The proof-source file MO428490_Prelean_Pell.lean now includes:
  pell_yn_dvd_multiple
  pell_yn_coprime_xn_multiple
  pell_yn_euclidean_decomposition

The key quotient/remainder identity is:
  Y_n = X_(m*(n/m))*Y_(n%m) + Y_(m*(n/m))*X_(n%m).

Also, Y_m divides Y_(m*(n/m)), and X_(m*(n/m)) is coprime to Y_m.
Together these are the precise inputs for showing:
  gcd(Y_m,Y_n) = gcd(Y_m,Y_(n%m)),
then applying Nat.gcd.induction to obtain full Pell strong divisibility.
The final gcd reduction theorem is not yet written or verified.

This is proof-source preparation only. The existing #09 precompile
request remains correctly bound to its donor module source commit
38ff4ca162b2d16f3488ed3301f16baea9606758; the proof-source file is not
part of the donor-only target and no new precompile request is needed.

Updated six-file line count:
  Layer0 39
  Layer1 226
  Arithmetic 254
  QuadraticUnit 288
  Pell bridge 81
  NativeImports 164
  total 1052
Baseline 526 lines; net +526 Lean lines.
The Pell proof-source extension adds 21 lines since the preceding
six-file snapshot (1031 lines).


## Pell strong-divisibility proof pre-Lean and gcd-transport donor #10

The Pell proof source now contains the complete Euclidean closure candidate:
  gcd_add_of_dvd_right
  gcd_mul_left_cancel_of_coprime
  pell_yn_gcd_euclidean
  pell_yn_strong_divisibility
  lucasU4_strong_divisibility

Proof structure:
1. If a|c, then gcd(a,b+c)=gcd(a,b), proved by divisibility universal properties.
2. If Coprime(a,x), then gcd(a,x*y)=gcd(a,y), by Euclid cancellation.
3. Pell quotient/remainder identity and Y_m|Y_(m*(n/m)) reduce
   gcd(Y_m,Y_n) to gcd(Y_m,Y_(n%m)).
4. Nat.gcd.induction closes the two-index recursion.
5. The recurrence identification transfers the result to U_n(4).

This is a full strong-divisibility proof candidate on paper/source, but
not B-Tier-closed until native compilation and static axiom inspection
confirm the declarations. It remains separate from the import-only
precompile module.

The donor module adds the exact gcd transport APIs:
  Nat.dvd_antisymm
  Nat.dvd_add_iff_left
  Nat.Coprime.dvd_mul_right
  Nat.dvd_mul_of_dvd_left
  Nat.dvd_mul_of_dvd_right
  Nat.gcd_greatest

Immutable precompile request #10:
  mo428490-native-precompile-e04-20261225-10
  source commit 92db21d761eec997cc29e833d82493673ca05e5e
  package Irrationality-operator
  target +NativeImports.MO428490:leanArts
  worker leaner-e-04
  Test request file requests/mo428490-native-precompile-e04-20261225-10.json
  publication acknowledgement 1441e22762b0efdf2bcf9a87336f85f5d4933470
  read-back SHA 0e907ffa9dcbd70622be04b38fb3a49e4c1467b4

Request read-back verifies all five fields. State SUBMITTED only.
QUEUED/RUNNING/FINISHED, native exit and cache receipt UNKNOWN.
No serious proof attempt is running; classification remains ! PRECOMPILE.

Updated six-file Lean source count:
  Layer0 39
  Layer1 226
  Arithmetic 254
  QuadraticUnit 288
  Pell bridge 157
  NativeImports 172
  total 1136
Baseline 526 lines; net +610 Lean lines.
Since the preceding 1052-line snapshot, the Pell proof source adds
76 lines and the native donor module adds 8 lines: net +84 lines.


## c=3 Fibonacci-even Lucas bridge and gcd-scaling donor — request #11

Created:
  CHEBYSHEV_LUCAS_LEHMER/MO428490_Prelean_Fibonacci.lean

Candidate declarations:
  lucasU3
  fib_four_step
  lucasU3_eq_fib_even
  gcd_even_indices
  fib_even_strong_divisibility
  lucasU3_strong_divisibility

The identity is:
  U_n(3)=F_(2n).
It is proved from the four-step Fibonacci recurrence
  F_(n+4)=3F_(n+2)-F_n.
Native Nat.fib_gcd and the common-factor gcd scaling identity
Nat.gcd_mul_left then transfer Fibonacci strong divisibility to
the even-index subsequence and hence to U_n(3).

The donor module adds:
  Nat.gcd_mul_left

Immutable request #11:
  mo428490-native-precompile-e04-20261225-11
  source commit ec41de67d044ba4ad2bc28413e00a5a00000f3bc
  package Irrationality-operator
  target +NativeImports.MO428490:leanArts
  worker leaner-e-04
  Test request file requests/mo428490-native-precompile-e04-20261225-11.json
  publication acknowledgement 0cc4e90dd41e3a3ac0f888f926acc35372dcb318
  request read-back SHA de2c20b9d56e755ea17a37b843a0e509459f459b

Request read-back verifies all five fields. State SUBMITTED only.
QUEUED/RUNNING/FINISHED, native exit and cache receipt UNKNOWN.
PRECOMPILE_ONLY; no proof candidate is imported into the donor module.

The c=3 and c=4 strong-divisibility candidates are now both present
in separate proof-source files:
  MO428490_Prelean_Fibonacci.lean
  MO428490_Prelean_Pell.lean
Both remain uncompiled and must not be promoted to BX until native
compilation and axiom checks.

Updated seven-file Lean source count:
  Layer0 39
  Layer1 226
  Arithmetic 254
  QuadraticUnit 288
  Pell bridge 157
  Fibonacci bridge 64
  NativeImports 173
  total 1201
Baseline 526 lines; net +675 Lean lines.
Since the preceding 1136-line snapshot, +65 lines:
  +64 Fibonacci proof-source lines
  +1 native gcd-scaling #check line.


## Exact Frobenius / quadratic-character donor expansion — request #12

Expanded NativeImports/MO428490.lean with the exact native declarations:
  FiniteField.orderOf_frobeniusAlgHom
  FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic
  FiniteField.roots_X_pow_card_sub_X
  ZMod.frobenius_zmod
  ZMod.orderOf_units_dvd_card_sub_one
  ZMod.orderOf_dvd_card_sub_one
  IntermediateField.adjoin.finrank
  Polynomial.Irreducible.natDegree_dvd_finrank

Static source inspection matched all eight declarations to the pinned
native source files. These are the precise ingredients for the remaining
Legendre branch:
- χ(D,q)=1: D is a square in ZMod q, so the quadratic trace polynomial
  splits and Frobenius fixes the selected root; use the prime-field
  order-divides-q−1 theorem.
- χ(D,q)=−1: D is nonsquare, so the quadratic is irreducible; the
  generated simple extension has degree two, and Frobenius has order
  two, yielding t^q=t⁻¹ and order divides q+1.

This route is now attached to the native donor surface. The actual
quadratic-formula/irreducibility and Frobenius-action bridge remains
to be formalized in proof source; no endpoint is promoted by #check.

Immutable request #12:
  mo428490-native-precompile-e04-20261225-12
  source commit 5ce9738e8e7374903cf72c134e279c0a6df039c5
  package Irrationality-operator
  target +NativeImports.MO428490:leanArts
  worker leaner-e-04
  Test request file requests/mo428490-native-precompile-e04-20261225-12.json
  publication acknowledgement 078830dfb2a36acd9dd37674c5c993101d2ed012
  request read-back SHA 12954d4ed267e1cbf21b3e4204c3660419aaa152

Read-back verifies all five fields. State SUBMITTED only.
QUEUED/RUNNING/FINISHED, native exit and cache receipt UNKNOWN.
PRECOMPILE_ONLY; no proof candidate is imported into the donor module.

Updated seven-file Lean source count:
  Layer0 39
  Layer1 226
  Arithmetic 254
  QuadraticUnit 288
  Pell bridge 157
  Fibonacci bridge 64
  NativeImports 181
  total 1209
Baseline 526 lines; net +683 Lean lines.
Since the preceding 1201-line snapshot, +8 lines, all native #check
attachments. No mathematical proof source lines were added in this batch.


## Quadratic discriminant / polynomial-root donor expansion — request #14

Expanded the donor module with eight exact native declarations:
  FiniteField.unit_isSquare_iff
  FiniteField.isSquare_iff
  Polynomial.separable_iff_derivative_ne_zero
  Polynomial.Irreducible.separable
  Polynomial.mem_roots
  Polynomial.mem_roots'
  Polynomial.card_roots_le_one_of_irreducible
  Polynomial.roots_eq_zero_of_irreducible_of_natDegree_ne_one

Added explicit imports:
  Mathlib.FieldTheory.Separable
  Mathlib.Algebra.Polynomial.Roots

Static source inspection matched all eight declarations to their native
source files. These supply the square/nonsquare and polynomial-root
infrastructure for the discriminant D=c²−4. The intended bridge is:
  χ(D,q)=1 ↔ D is square ↔ X²-cX+1 splits over ZMod q;
  χ(D,q)=−1 ↔ D nonsquare ↔ X²-cX+1 has no base-field root,
with irreducibility then giving degree two for the simple extension.
The explicit quadratic-formula proof and Frobenius action on the chosen
trace root remain to be formalized. This is donor preparation, not E22
closure or a serious target proof attempt.

Immutable request #14:
  mo428490-native-precompile-e04-20261225-14
  source commit c93b05307b0aee184f31dfc5e73eee13b4dfa880
  package Irrationality-operator
  target +NativeImports.MO428490:leanArts
  worker leaner-e-04
  Test request file requests/mo428490-native-precompile-e04-20261225-14.json
  publication acknowledgement b73509c6a2e2b7ae40a98bf4ba2746fa7d441325
  request read-back SHA 879d8f5f022f37c704d9a47a3b32c594ed4ae4d9

Read-back verifies all five fields. State SUBMITTED only.
QUEUED/RUNNING/FINISHED, native exit and cache receipt UNKNOWN.
PRECOMPILE_ONLY; proof candidates are not imported.

Updated seven-file Lean source count:
  Layer0 39
  Layer1 226
  Arithmetic 254
  QuadraticUnit 288
  Pell bridge 157
  Fibonacci bridge 64
  NativeImports 193
  total 1221
Baseline 526 lines; net +695 Lean lines.
Since the preceding 1209-line snapshot, +12 lines: eight #check
declarations and four explicit import lines. Proof-source delta is 0.


## Quadratic Vieta root reconstruction donor — request #15

Added the native polynomial theorem family:
  Polynomial.roots_quadratic_eq_pair_iff_of_ne_zero
  Polynomial.aroots_quadratic_eq_pair_iff_of_ne_zero
  Polynomial.roots_quadratic_eq_pair_iff_of_ne_zero'
  Polynomial.aroots_quadratic_eq_pair_iff_of_ne_zero'

Explicit import:
  Mathlib.RingTheory.Polynomial.SmallDegreeVieta

These are Vieta iff interfaces: for a quadratic with nonzero leading
coefficient, the roots are exactly a prescribed pair iff their sum and
product match the coefficient relations. This is a more direct route
than generic root counting for the split discriminant branch. With
s²=D=c²−4, the intended roots are (c+s)/2 and (c−s)/2; their sum is c
and product is 1. The native Vieta theorem can then certify that the
quadratic trace polynomial has exactly this pair of roots.

The corresponding aroots theorem is relevant for comparing base-field
roots with the chosen algebraic-closure trace unit. The explicit
Frobenius-fixes-selected-root argument remains proof work.

Immutable request #15:
  mo428490-native-precompile-e04-20261225-15
  source commit 4cc3c38faab644512c791eb3b78bc1fceccdb4ac
  package Irrationality-operator
  target +NativeImports.MO428490:leanArts
  worker leaner-e-04
  Test request file requests/mo428490-native-precompile-e04-20261225-15.json
  publication acknowledgement 9dd02374e15e77ec8489d59328e8e5aae3a1f29b
  request read-back SHA bf231c421dce33dea284e658a45c0bda09aa5437

Read-back verifies all five fields. State SUBMITTED only.
QUEUED/RUNNING/FINISHED, native exit and cache receipt UNKNOWN.
PRECOMPILE_ONLY; no proof candidate is imported.

Updated eight-file Lean source count:
  Layer0 39
  Layer1 226
  Arithmetic 254
  QuadraticUnit 288
  Pell bridge 157
  Fibonacci bridge 64
  Legendre bridge 40
  NativeImports 200
  total 1268
Baseline 526 lines; net +742 Lean lines.
Since the preceding 1261-line snapshot, +7 lines: one explicit import,
four #check declarations, and two section/spacing lines. No proof-source
lines were added in this batch.


## Split-polynomial root descent donors and nonsplit Frobenius bridge — request #16

NativeImports/MO428490.lean now explicitly imports
  Mathlib.Algebra.Polynomial.Splits
and checks:
  Polynomial.splits_iff_card_roots
  Polynomial.Splits.mem_range_of_isRoot
  Polynomial.Splits.roots_map_of_injective
  FiniteField.roots_X_pow_card_sub_X
  FiniteField.X_pow_card_sub_X_natDegree_eq
  FiniteField.X_pow_card_sub_X_ne_zero

These are the key donors for the nonsplit branch. The native finite-field
theorem says X^(#K)-X has exactly all base-field roots; splits_iff_card_roots
upgrades that to a splitting certificate, and Splits.mem_range_of_isRoot
then proves every root in the algebraic closure lies in the embedded base
field. Thus a Frobenius-fixed element must lie in K.

New proof-source candidate:
  MO428490_Prelean_FrobeniusNonsplit.lean
Candidate declarations:
  frobenius_fixed_mem_range
  tracePolynomial_root_not_in_range
  frobenius_sends_traceUnit_to_inv_of_nonsquare
  traceUnit_order_dvd_card_add_one_of_nonsquare

The nonsquare discriminant excludes any base-field root of X²−cX+1:
if x were a base-field root, (2x−c)²=c²−4 would make the discriminant
square. Therefore Frobenius cannot fix traceUnit. Since it must send it
to one of the two reciprocal roots, it sends it to traceUnit⁻¹.
This yields the exact q+1 order bound.

The split bridge was also extended with:
  traceUnit_order_dvd_card_sub_one_of_isSquare
so the two branches now give exact q−1 and q+1 bounds separately.

Immutable request #16:
  mo428490-native-precompile-e04-20261225-16
  source commit 397a3446c7a36f7800fab98f8774fe157f9b4770
  package Irrationality-operator
  target +NativeImports.MO428490:leanArts
  worker leaner-e-04
  Test request file requests/mo428490-native-precompile-e04-20261225-16.json
  publication acknowledgement 34de9de07c6e137e9e4aaaef7783358563da39fd
  request read-back SHA a9b4688006a8400b3964ee67fae3f42b5693c778

Request read-back verifies all five fields. State SUBMITTED only.
QUEUED/RUNNING/FINISHED, native exit and cache receipt UNKNOWN.
PRECOMPILE_ONLY; proof candidates are not imported by the donor target.

Updated eleven-file Lean source count:
  Layer0 39
  Layer1 226
  Arithmetic 254
  QuadraticUnit 288
  Pell bridge 157
  Fibonacci bridge 64
  Legendre bridge 42
  QuadraticFormula bridge 70
  FrobeniusSplit bridge 134
  FrobeniusNonsplit bridge 86
  NativeImports 209
  total 1569
Baseline 526 lines; net +1043 Lean lines.
Since the preceding 1455-line snapshot, +114 lines:
  +19 split-Frobenius order-bound lines
  +86 nonsplit-Frobenius proof-source lines
  +9 native donor import/check lines.


## Exact Legendre order branch and proof-source pre-Lean

The nonsplit candidate now includes an explicit contradiction elimination
in the fixed-root branch. A separate exact order wrapper was created:
  MO428490_Prelean_OrderByCharacter.lean
  traceUnit_order_legendre_cases

It combines:
  discriminant_legendre_cases
  traceUnit_order_dvd_card_sub_one_of_isSquare
  traceUnit_order_dvd_card_add_one_of_nonsquare
to obtain the exact two-case order bound:
  Legendre(D,q)=+1 ⇒ ord(t)|(q−1)
  Legendre(D,q)=−1 ⇒ ord(t)|(q+1).

No new native imports were needed beyond request #16. The exact local
order source remains uncompiled and unaudited; this is pre-Lean only.

Updated twelve-file Lean source count:
  Layer0 39
  Layer1 226
  Arithmetic 254
  QuadraticUnit 288
  Pell bridge 157
  Fibonacci bridge 64
  Legendre bridge 42
  QuadraticFormula bridge 70
  FrobeniusSplit bridge 134
  FrobeniusNonsplit bridge 87
  OrderByCharacter bridge 37
  NativeImports 209
  total 1607
Baseline 526 lines; net +1081 Lean lines.
Since the preceding 1455-line snapshot, +152 lines:
  +19 split-Frobenius q−1 order bridge
  +87 nonsplit-Frobenius root descent and q+1 bridge
  +37 exact Legendre-indexed order wrapper
  +9 native split-polynomial donor lines.


## Local order wrapper normalization

MO428490_Prelean_OrderByCharacter.lean now rewrites the extension-field
cardinality using ZMod.card, so the resulting order bounds are stated
with the prime q itself. It also explicitly carries the odd-characteristic
instance NeZero (2 : ZMod q), as required by the quadratic formula branch.

Final tracked source count after this source normalization:
  12 Lean files, 1611 lines total
  baseline 526 lines; net +1085 Lean lines.


## Fixed-field / quadratic-extension donor expansion — request #17

Added exact native declarations to NativeImports/MO428490.lean:
  IntermediateField.isSimpleOrder_of_finrank_prime
  Subalgebra.isSimpleOrder_of_finrank_prime
  AlgHom.mem_equalizer
  Algebra.IsAlgebraic.algEquivEquivAlgHom
  FiniteField.frobeniusAlgEquivOfAlgebraic
  FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic

Static inspection of the pinned project-native source confirms:
- IntermediateField.isSimpleOrder_of_finrank_prime : Nat.Prime (finrank F E) →
  IsSimpleOrder (IntermediateField F E).
- Subalgebra.isSimpleOrder_of_finrank_prime : (finrank F A).Prime →
  IsSimpleOrder (Subalgebra F A).
- frobeniusAlgEquivOfAlgebraic is the algebraic-closure Frobenius
  automorphism; its order is exactly the extension degree.
- AlgHom.mem_equalizer gives the elementwise fixed-point criterion.

These operators support an alternate, field-theoretic proof of the
nonsplit branch: establish the quadratic trace extension has degree 2,
show Frobenius is the nonidentity automorphism, and use the degree-two
fixed-field dichotomy to conclude it swaps the two roots. This can
simplify the existing polynomial-root descent proof. No new proof
declaration is asserted from these imports.

Immutable request #17:
  mo428490-native-precompile-e04-20261225-17
  source commit c8058b78e053f2cdf454c772a1f5512cd4630722
  package Irrationality-operator
  target +NativeImports.MO428490:leanArts
  worker leaner-e-04
  Test request file requests/mo428490-native-precompile-e04-20261225-17.json
  publication acknowledgement d59754abc798f9d2b71277bc2ad6e85d808faa13
  request read-back SHA c26ec099aa9ad93e1ca0b31e2f1ba783a83d3941

Read-back verifies all five fields. State SUBMITTED only.
QUEUED/RUNNING/FINISHED, native exit and cache receipt UNKNOWN.
PRECOMPILE_ONLY; no serious proof attempt is running.

Updated twelve-file Lean source count:
  Layer0 39
  Layer1 226
  Arithmetic 254
  QuadraticUnit 288
  Pell bridge 157
  Fibonacci bridge 64
  Legendre bridge 42
  QuadraticFormula bridge 70
  FrobeniusSplit bridge 134
  FrobeniusNonsplit bridge 87
  OrderByCharacter bridge 41
  NativeImports 217
  total 1619
Baseline 526 lines; net +1093 Lean lines.
Since the preceding 1611-line snapshot, +8 lines, all native import
donor checks and section separation; proof-source delta 0.


## Fixed-point field / Galois action donors — request #18

Added explicit import:
  Mathlib.FieldTheory.Fixed

Attached native declarations:
  FixedPoints.subfield
  FixedPoints.finrank_eq_card
  FixedPoints.finrank_le_card
  FixedPoints.toAlgAut_bijective
  FixedPoints.toAlgAutMulEquiv
  FixedPoints.toAlgAut_surjective
  FixedPoints.minpoly_eq_minpoly
  FixedPoints.minpoly.irreducible

The pinned native source confirms the key theorem:
  FixedPoints.finrank_eq_card :
    [Fintype G] [FaithfulSMul G F] →
    finrank (FixedPoints.subfield G F) F = Fintype.card G

This gives a direct fixed-field dimension theorem for finite faithful
automorphism groups. For the quadratic trace extension, the intended
route is to restrict Frobenius to the degree-two field K(t), prove the
restriction is faithful/nontrivial, and identify its fixed field with K.
This offers a second, field-theoretic route to the nonsplit inversion
result, alongside the polynomial X^q-X root-descent proof.

Immutable request #18:
  mo428490-native-precompile-e04-20261225-18
  source commit 4605c0491940e3349ce36382539b12903d089a8d
  package Irrationality-operator
  target +NativeImports.MO428490:leanArts
  worker leaner-e-04
  Test request file requests/mo428490-native-precompile-e04-20261225-18.json
  publication acknowledgement 7beac4ad920a4a69351e3f2a9ed5544b91d9b843
  request read-back SHA 8fe7d805c90ff98748329f948c836aec592966cb

Read-back verifies all five fields. State SUBMITTED only.
QUEUED/RUNNING/FINISHED, native exit and cache receipt UNKNOWN.
PRECOMPILE_ONLY; no serious proof attempt is running.

Updated twelve-file Lean source count:
  Layer0 39
  Layer1 226
  Arithmetic 254
  QuadraticUnit 288
  Pell bridge 157
  Fibonacci bridge 64
  Legendre bridge 42
  QuadraticFormula bridge 70
  FrobeniusSplit bridge 134
  FrobeniusNonsplit bridge 87
  OrderByCharacter bridge 41
  NativeImports 228
  total 1630
Baseline 526 lines; net +1104 Lean lines.
Since the preceding 1619-line snapshot, +11 lines:
  +1 explicit Mathlib.FieldTheory.Fixed import
  +8 FixedPoints #check declarations
  +2 section spacing.
Proof-source delta 0.


## Native Lucas primality / primitive-order theorem donors — request #19

Expanded NativeImports/MO428490.lean with:
  lucas_primality
  reverse_lucas_primality
  lucas_primality_iff
  orderOf_eq_of_pow_and_pow_div_prime
  Nat.card_units_zmod_lt_sub_one
  ZMod.isCyclic_units_prime
  IsCyclic.exists_generator
  orderOf_eq_card_of_forall_mem_zpowers
  orderOf_dvd_iff_pow_eq_one

The pinned native LucasPrimality source signatures were inspected.
lucas_primality proves primality from a primitive-order certificate:
  a^(p−1)=1
  ∀ prime q|p−1, a^((p−1)/q)≠1.
reverse_lucas_primality constructs such a witness from primality,
and lucas_primality_iff packages the equivalence. This is not the
same criterion as MO-428490's Chebyshev congruence, but it provides a
native target interface if the Chebyshev/Lucas trace unit can be shown
to generate the full unit group modulo N.

orderOf_eq_of_pow_and_pow_div_prime is especially relevant: it turns
a complete set of prime-divisor noncollapse checks into an exact
multiplicative order. ZMod.isCyclic_units_prime and the generator
theorems provide the reverse direction and primitive-root construction.

Immutable request #19:
  mo428490-native-precompile-e04-20261225-19
  source commit 34111534be943c6593c5a275d9816167b298bebe
  package Irrationality-operator
  target +NativeImports.MO428490:leanArts
  worker leaner-e-04
  Test request file requests/mo428490-native-precompile-e04-20261225-19.json
  publication acknowledgement d5844ca69068f732db38776635531548a9e4c78a
  request read-back SHA 25d1283e51d4c51974d6aad9655e8c5c3b7dbfd9

Read-back verifies all five fields. State SUBMITTED only.
QUEUED/RUNNING/FINISHED, native exit and cache receipt UNKNOWN.
PRECOMPILE_ONLY; no serious proof attempt is running.

Updated twelve-file Lean source count:
  Layer0 39
  Layer1 226
  Arithmetic 254
  QuadraticUnit 288
  Pell bridge 157
  Fibonacci bridge 64
  Legendre bridge 42
  QuadraticFormula bridge 70
  FrobeniusSplit bridge 134
  FrobeniusNonsplit bridge 87
  OrderByCharacter bridge 41
  NativeImports 239
  total 1652
Baseline 526 lines; net +1126 Lean lines.
Since the preceding 1630-line snapshot, +22 lines:
  +9 native Lucas/primitive-order #checks
  +13 blank lines/section spacing in the donor module.
Proof-source delta 0.


## Line-count correction for #19

Exact refetch of all twelve tracked Lean files gives 1,641 total lines,
not 1,652. The native-import module is 239 lines (previously 228),
so the actual batch delta is +11 lines, not +22. Baseline remains 526;
cumulative net delta is +1,115 lines. The proof-source delta remains 0.


## Prime-power allocation / coprime Lucas-factor donors — request #20

Expanded NativeImports/MO428490.lean with:
  Nat.eq_iff_prime_padicValNat_eq
  Nat.prod_primeFactors_pow_factorization
  Nat.pairwise_coprime_pow_primeFactors_factorization
  Nat.dvd_iff_prime_pow_dvd_dvd
  Nat.Coprime.dvd_mul_left
  Nat.Coprime.dvd_mul_right
  Nat.Coprime.pow
  Nat.Coprime.pow_left
  Nat.Coprime.pow_right

Pinned native source signatures inspected. The prime-power factorization
theorem reconstructs every nonzero N as the product of q^(v_q(N)) over
its prime factors; the pairwise-coprime theorem makes these components
pairwise coprime. The prime-p-adic-valuation equality theorem reconstructs
equality from all prime valuations. The Coprime.dvd_mul_left/right
interfaces are the exact cancellation tools needed to allocate q^e
wholly to one Lucas factor once gcd(U_A,U_B) is coprime to N.

Mathematical bridge now explicit:
  N | U_A U_B
  + gcd(U_A,U_B) coprime to N
  ⇒ each prime-power component q^e || N divides exactly one side
  ⇒ split N = N_A*N_B with N_A|U_A, N_B|U_B and Coprime(N_A,N_B).

The decomposition theorem itself has not yet been written. This is donor
preparation, not closure of composite exclusion.

Immutable request #20:
  mo428490-native-precompile-e04-20261225-20
  source commit d5a955e21c0c6a669dbe2976e7db7482c7fe02b7
  package Irrationality-operator
  target +NativeImports.MO428490:leanArts
  worker leaner-e-04
  Test request file requests/mo428490-native-precompile-e04-20261225-20.json
  publication acknowledgement e18fa878097088bce11c822ebc2bcf1a2c4d8cd5
  request read-back SHA 8c6736d2d5e15c6b1bb10ae599bf3e000364532a

Read-back verifies all five fields. State SUBMITTED only.
QUEUED/RUNNING/FINISHED, native exit and cache receipt UNKNOWN.
PRECOMPILE_ONLY; no serious proof attempt is running.

Updated twelve-file Lean source count:
  Layer0 39
  Layer1 226
  Arithmetic 254
  QuadraticUnit 288
  Pell bridge 157
  Fibonacci bridge 64
  Legendre bridge 42
  QuadraticFormula bridge 70
  FrobeniusSplit bridge 134
  FrobeniusNonsplit bridge 87
  OrderByCharacter bridge 41
  NativeImports 250
  total 1652
Baseline 526 lines; net +1126 Lean lines.
Since the preceding 1641-line snapshot, +11 lines, all native donor
#checks; proof-source delta 0.


## Index-gcd and prime-power escalation donors — request #21

New source bridge:
  MO428490_Prelean_FactorAllocation.lean

Candidate declarations:
  split_indices_gcd_dvd_base_gcd
  lucasU3_factor_gcd
  lucasU4_factor_gcd
  lucasU3_common_factor_index
  lucasU4_common_factor_index

For a packaged split A+B=M and A−B=k:
  gcd(A,B) | gcd(M,k).
This is proved directly by transporting divisibility through the sum
and difference identities. Existing c=3 Fibonacci-even and c=4 Pell
strong-divisibility candidates then identify:
  gcd(U_A(3),U_B(3)) = U_gcd(A,B)(3)
  gcd(U_A(4),U_B(4)) = U_gcd(A,B)(4).
The remaining arithmetic is to exploit gcd(A,B)|gcd(M,k) to show this
common Lucas factor is coprime to N in each of the four cases.

Added native donor checks:
  Nat.succ_dvd_or_succ_dvd_of_succ_sum_dvd_mul
  Nat.Prime.dvd_mul
  Nat.Coprime.dvd_mul_left
  Nat.Coprime.dvd_mul_right

The inspected native theorem has exact signature:
  p^k|m → p^l|n → p^(k+l+1)|m*n
  → p^(k+1)|m ∨ p^(l+1)|n.
This is the one-step prime-power escalation needed to prove that a
prime-power dividing a product of coprime Lucas factors must be
allocated wholly to one side. It is stronger and more targeted than
merely using generic factorization decomposition.

Immutable request #21:
  mo428490-native-precompile-e04-20261225-21
  source commit 2243e5a8e0ab14160b2e38580889257c78d52751
  package Irrationality-operator
  target +NativeImports.MO428490:leanArts
  worker leaner-e-04
  Test request file requests/mo428490-native-precompile-e04-20261225-21.json
  publication acknowledgement 12fbba3aaf1b6ab235fe50c5b15fccda8da6b416
  request read-back SHA c10f0e98968595705140533a691ef9d6ea11caad

Read-back verifies all five fields. State SUBMITTED only.
QUEUED/RUNNING/FINISHED, native exit and cache receipt UNKNOWN.
PRECOMPILE_ONLY; no serious proof attempt is running.

Updated thirteen-file Lean source count:
  Layer0 39
  Layer1 226
  Arithmetic 254
  QuadraticUnit 288
  Pell bridge 157
  Fibonacci bridge 64
  Legendre bridge 42
  QuadraticFormula bridge 70
  FrobeniusSplit bridge 134
  FrobeniusNonsplit bridge 87
  OrderByCharacter bridge 41
  FactorAllocation bridge 61
  NativeImports 263
  total 1726
Baseline 526 lines; net +1200 Lean lines.
Since the preceding 1652-line snapshot, +74 lines:
  +61 factor-allocation proof-source lines
  +13 native donor/import lines.


## Prime-power allocation support — request #22

Attached native support:
  Nat.dvd_sub
  Nat.dvd_pow_self
  Nat.eq_one_of_dvd_coprimes
  Nat.Prime.ne_one
  Nat.mul_dvd_of_dvd_div
  Nat.Prime.dvd_mul

The prime-power proof candidate now has its exact support surface
attached. The split-index gcd source was also corrected to pass the
B≤A witness required by natural subtraction.

Four-case arithmetic inspection yields:
  k(2)∈{2,4}
  k(−2)∈{0,2}
  k(3)∈{3,5}
  k(−3)∈{1,3}.
Together with gcd(A,B)|gcd(M,k) and the c=3/c=4 strong-divisibility
candidates, the common Lucas-factor gcd is coprime to N in every
branch except a=−2,k=0. In that exceptional branch A=B=2^(p−1),
so the test gives N|U_A(3)^2 and requires a separate valuation argument.

Immutable request #22:
  mo428490-native-precompile-e04-20261225-22
  target +NativeImports.MO428490:leanArts
  worker leaner-e-04
  publication/read-back verified.
Execution and cache receipt remain UNKNOWN.

Current tracked Lean source: 14 files, 1791 lines.
Baseline 526; net +1265 Lean lines.
Latest batch: +8 lines (native donor checks); proof-source delta 0.


## Exceptional diagonal branch — native donor precompile #23

The remaining diagonal branch is a=-2, k=0, A=B=2^(p-1), and
requires controlling N | U_A(3)^2.

Added six native checks in NativeImports/MO428490.lean:
- Nat.pow_dvd_iff_le_padicValNat
- padicValNat.eq_zero_of_not_dvd
- padicValNat_dvd_iff_le
- orderOf_pow_dvd
- orderOf_dvd_iff_pow_eq_one
- orderOf_eq_card_of_forall_mem_zpowers

Immutable request #23:
- request: requests/mo428490-native-precompile-e04-20261225-23.json
- source commit: b5f8f7c55af96b5b83f066ca97d25d4828ccdd1a
- package: Irrationality-operator
- target: +NativeImports.MO428490:leanArts
- worker: leaner-e-04
- publication and exact request read-back verified.

Worker lifecycle and native result are UNKNOWN. No serious theorem attempt
is running. PRECOMPILE ONLY.

Exact source count: 1801 Lean lines across fourteen files.
Baseline: 526; cumulative delta: +1275.
This batch: +10 Lean lines, all native donor declarations.



## Mersenne shortened-harness donor — precompile #24

Existing project-native source inspected:
  attack-on-primes/MersenneShortenedHarness.lean
  source commit df4481712434cfe127dd1a955f3c13fce9ceceb5

Relevant declarations:
  MersenneShortenedHarness.local_order_restriction
  MersenneShortenedHarness.signed_divisor_exclusion
  MersenneShortenedHarness.shortened_sound

The donor is specialized to x ↦ x^2−2. It supplies an order/divisor
exclusion architecture relevant to WX1, but needs a proved adapter to
the MO-428490 c=3 Lucas recurrence.

Immutable request #24:
  requests/mo428490-native-donor-mersenne-e04-20261225-24.json
  package AttackOnPrimes
  target +MersenneShortenedHarness:leanArts
  worker leaner-e-04
  source commit df4481712434cfe127dd1a955f3c13fce9ceceb5
  publication commit 79c9565af22cc81048dfb991cb32efbd0b8e81d5
  read-back SHA 6b86d301080789f24c64d281260d386a178adefa

SUBMITTED only; native result and cache receipt UNKNOWN.


## Least-prime-factor order forcing — precompile #25

Added native checks:
  Nat.eq_prime_pow_of_dvd_least_prime_pow
  Nat.minFac_sq_le_self
  Nat.minFac_dvd
  Nat.minFac_prime
  orderOf_le_card_univ
  Fintype.card_units_lt
  Units.coeHom
  Units.ext
  ZMod.neg_one_ne_one

These are the key structural interfaces in Mathlib's Lucas-Lehmer
minimum-factor argument: exact order is combined with a lower bound
on the least prime divisor to exclude compositeness. The MO-specific
trace-unit adapter remains unproved.

Immutable request #25:
  source commit 4774e273cbd0a3c81a2a9a19b594c2e42fa20f3b
  package Irrationality-operator
  target +NativeImports.MO428490:leanArts
  worker leaner-e-04
  publication commit 05fcd090ad93a1ed3f3cfa8d7758441d22d35c8c
  read-back SHA f1b1263eb306a6d7aaa27087c043feb7225f85e5

SUBMITTED only; native result and cache receipt UNKNOWN.


## Prime-divisor and minimum-factor interfaces — precompile #26

Added explicit import:
  Mathlib.Data.Nat.Prime.Basic

New native checks:
  Nat.exists_dvd_of_not_prime2
  Nat.not_prime_iff_exists_dvd_lt
  Nat.coprime_of_lt_minFac
  Nat.gcd_eq_one_of_lt_minFac
  Nat.Prime.not_coprime_iff_dvd
  Nat.Prime.dvd_of_dvd_pow
  Nat.Prime.mul_eq_prime_sq_iff
  Nat.Prime.dvd_mul_of_dvd_ne

These give a native interface for producing a nontrivial composite
divisor, proving coprimality below the least prime factor, and
handling prime-square factorization. The exceptional WX1 diagonal
case may use the last family, but no proof is claimed.

Immutable request #26:
  source commit 5672a8712b147e2a8ed065fac62fe08bdb252983
  package Irrationality-operator
  target +NativeImports.MO428490:leanArts
  worker leaner-e-04
  publication commit b372d48cc86b5b45b69d374919c47178e1c53cb6
  read-back SHA d8be4690f76bbd7350be5d6cf18b2033f4c90814

Publication and exact request read-back confirmed. SUBMITTED only.
No worker lifecycle, native exit or cache receipt observed.

Current exact source count: fourteen Lean files, 1825 lines.
Baseline: 526; cumulative delta: +1299.
Latest batch: +12 Lean lines, all in NativeImports/MO428490.lean.
Proof-source delta: 0.

Signal ! PRECOMPILE ONLY; no serious theorem attempt is running.
Remaining WX endpoints: 4



## Lucas-Lehmer quadratic-unit transfer surface — precompile #27

Attached native declarations:
  LucasLehmer.X.closed_form
  LucasLehmer.X.card_units_lt
  LucasLehmer.mersenne_coe_X
  LucasLehmer.ω_pow_formula
  LucasLehmer.ω_pow_eq_neg_one
  LucasLehmer.ω_pow_eq_one
  LucasLehmer.two_lt_q
  LucasLehmer.sZMod_eq_s
  LucasLehmer.residue_eq_zero_iff_sMod_eq_zero
  LucasLehmer.lucasLehmerResidue
  LucasLehmer.order_ω
  LucasLehmer.order_ineq

These expose the complete useful internal spine of the existing
Lucas-Lehmer Mersenne proof: quadratic-algebra closed form, recurrence
residue, minimum-prime-factor quotient, exact unit order and cardinality
bound. The intended MO adapter must still identify its c=3 trace unit
with a suitable unit in LucasLehmer.X. No such isomorphism is claimed.

Immutable request #27:
  requests/mo428490-native-precompile-e04-20261225-27.json
  source commit 42ce6f4fb6caab81d626ddba749c61b341da3618
  package Irrationality-operator
  target +NativeImports.MO428490:leanArts
  worker leaner-e-04
  publication commit c9dfe2edb110985f022b4f8d3bd40dfbfd01af4f
  read-back SHA aed5b2b54c9f03998aec8615262ba5b21d1be752

SUBMITTED only; no worker lifecycle or native/cache receipt observed.

Exact source count: fourteen Lean files, 1840 lines.
Baseline: 526; net +1314 Lean lines.
Latest batch: +15 Lean lines, all native #check declarations.
Proof-source delta: 0.

Signal ! PRECOMPILE ONLY; no serious theorem attempt is running.
Remaining WX endpoints: 4



## Fibonacci addition, gcd transport and determinant identities — precompile #28

Added explicit import:
  Mathlib.Data.Int.Fib.Lemmas

Native declarations:
  Nat.fib_add
  Nat.fib_two_mul
  Nat.fib_two_mul_add_one
  Nat.fib_two_mul_add_two
  Nat.gcd_fib_add_self
  Nat.gcd_fib_add_mul_self
  Nat.fastFibAux_eq
  Nat.fastFib_eq
  Int.fib_succ_mul_fib_pred_sub_fib_sq
  Int.fib_add_sq_sub_fib_mul_fib_add_two_mul

These are useful because the c=3 Lucas-U sequence is the even-index
Fibonacci sequence. The identities expose addition/doubling, gcd
transport, Cassini and Catalan determinant relations. They strengthen
the arithmetic toolkit for WX1/WX2 without claiming a new proof.

Immutable request #28:
  source commit 5b787071acd4ff9c7097c9f3b0ba72decd38296c
  package Irrationality-operator
  target +NativeImports.MO428490:leanArts
  worker leaner-e-04
  publication commit e7d013e2abf485c944ec714e3b2f05093c60cc0b
  read-back SHA e01ac78b11f4ab427c4556824f93feaf9010f609

SUBMITTED only; no worker lifecycle or native/cache receipt observed.

Exact source count: fourteen Lean files, 1856 lines.
Baseline: 526; net +1330 Lean lines.
Latest batch: +16 Lean lines, all native import/#check additions.
Proof-source delta: 0.

Signal ! PRECOMPILE ONLY; no serious theorem attempt is running.
Remaining WX endpoints: 4



## Pell addition, subtraction and divisibility interfaces — precompile #29

New native checks:
  Pell.pellZd_add
  Pell.xn_add
  Pell.yn_add
  Pell.pellZd_sub
  Pell.xz_sub
  Pell.yz_sub
  Pell.xy_coprime
  Pell.y_mul_dvd
  Pell.y_dvd_iff
  Pell.xy_modEq_yn
  Pell.ysq_dvd_yy
  Pell.dvd_of_ysq_dvd
  Pell.yn_modEq_a_sub_one
  Pell.yn_modEq_two
  Pell.xn_modEq_x2n_add
  Pell.xn_modEq_x2n_sub
  Pell.xn_modEq_x4n_add
  Pell.xn_modEq_x4n_sub

These native results expose quadratic-ring addition/subtraction,
coordinate coprimality, strong divisibility, square-divisor descent,
and index congruences. They are relevant to the c=4 Pell realization
of MO's Lucas-U sequence and may replace portions of the custom gcd
proof. The U4-to-Pell adapter and global composite exclusion remain open.

Immutable request #29:
  source commit 3c5031ef294f396ed18fdcffb792653d75645f93
  package Irrationality-operator
  target +NativeImports.MO428490:leanArts
  worker leaner-e-04
  publication commit 0f71c78ca765c75cf460a1974b8e5cf2a0651f25
  read-back SHA 28b268c6e2059148266b10f4595b050fd1e60067

SUBMITTED only; no worker lifecycle or native/cache receipt observed.

Exact source count: fourteen Lean files, 1877 lines.
Baseline: 526; net +1351 Lean lines.
Latest batch: +21 Lean lines, all native #check additions.
Proof-source delta: 0.

Signal ! PRECOMPILE ONLY; no serious theorem attempt is running.
Remaining WX endpoints: 4



## Small-index divisor and modular conversion surface — precompile #30

New native checks:
  Nat.dvd_of_mod_eq_zero
  Nat.modEq_zero_iff_dvd
  Nat.dvd_prime
  Nat.Prime.dvd_iff_eq
  Nat.Prime.eq_two_or_odd
  Nat.Prime.odd_of_ne_two
  Nat.Coprime.mul_dvd_of_dvd_of_dvd
  Nat.Coprime.pow
  Nat.Coprime.pow_left
  Nat.Coprime.pow_right
  Nat.dvd_gcd
  Nat.gcd_dvd_left
  Nat.gcd_dvd_right

This surface supports the finite-index reduction: gcd(A,B)|gcd(M,k),
with k among 2,3,4,5, followed by exact small Lucas-term divisibility
and common-factor cancellation. It is an import/#check donor addition;
the signed-base gcd(N,U_g)=1 derivations remain open.

Immutable request #30:
  source commit 550d65275796e3bcbabd7de44395f46f5ad0cac9
  package Irrationality-operator
  target +NativeImports.MO428490:leanArts
  worker leaner-e-04
  publication commit 6efd1c6a780e230a035a7cd2601ac8d97265a64e
  read-back SHA fb7462062e7dae52cb253ddac8fe36cffc969f83

SUBMITTED only; no worker lifecycle or native/cache receipt observed.

Exact source count: fourteen Lean files, 1893 lines.
Baseline: 526; net +1367 Lean lines.
Latest batch: +16 lines, all native #check additions.
Proof-source delta: 0.

Signal ! PRECOMPILE ONLY; no serious theorem attempt is running.
Remaining WX endpoints: 4


## Explicit admitted public-endpoint work-check — #32

Added MO428490_AdmittedClosure.lean with four separately named
axioms, one for each public signed-base implication, and a theorem
assembling the exact public main statement. This permits compilation
of the endpoint shape while keeping every unresolved obligation
explicitly admitted. It is not a proof closure.

Request #32:
  requests/mo428490-admitted-prelean-e04-20261225-32.json
  source commit 2a20adba25ad722ce2fa573d3b380eb5e36ee1a8
  target +MO428490Prelean:leanArts
  worker leaner-e-04
  publication commit fca7d85b1870bdd7483d0b0486eeac8d9addf7de
  request read-back SHA 35143663cf215b7b877c0226b558ad0ef52997f3

Publication/read-back confirmed; native execution/cache receipt UNKNOWN.
Lean delta: +50 lines.
