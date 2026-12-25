# MO-428490 — Native Lean Endpoint Prebuild
Date: 2026-12-25
Status: static source preparation only; no Lean execution or worker submission.

## Authority and target
Public source: https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-428490.lean
Exact source blob: ed9657c3b2c95093a42514768a005bccc3b331f1
Keep OMA.S_mo_428490.main and every public definition unchanged.

Native library source inspected:
- Mathlib.RingTheory.Polynomial.Chebyshev
  source: LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/RingTheory/Polynomial/Chebyshev.lean
  blob: 3fbf87b5ac1d43fc3c1ca77f594cddc77fe5379f
- Mathlib.NumberTheory.LucasLehmer
- Mathlib.NumberTheory.LucasPrimality
- Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
- Mathlib.FieldTheory.Finite.Basic
- attack-on-primes/MersenneShortenedHarness.lean
  blob: 6df31adac3d20adc62bbf384bde4e4f8de43761d

All declarations below are planned endpoint names, not claims that these theorems already exist or compile. Namespaces can be adjusted to match the actual package layout, while preserving the public endpoint.

## Layer 0 — Definitions and exact recurrence bridges

### E00 V_eq_C_eval
Planned type:
  theorem V_eq_C_eval (n : ℕ) (c : ℤ) :
    OMA.S_mo_428490.V n c =
      (Polynomial.Chebyshev.C ℤ (n : ℤ)).eval c

Purpose: identify the public V recurrence with native Vieta–Lucas polynomial C.
Proof ingredients: V 0/V 1, C_zero/C_one, C_add_two, Nat.twoStepInduction.

### E01 V_comp
Planned type:
  theorem V_comp (i j : ℕ) (c : ℤ) :
    V j (V i c) = V (i*j) c

Proof donor: Polynomial.Chebyshev.C_mul (m j) (n i), followed by eval_comp and E00. This replaces a bespoke trace-composition induction.

### E02 lucasU and lucasU_eq_chebyshev_S
Define:
  lucasU : ℕ → ℤ → ℤ
  lucasU 0 c = 0
  lucasU 1 c = 1
  lucasU (n+2) c = c*lucasU(n+1)c-lucasU(n)c

Identify it with the rescaled second-kind polynomial S, or with the existing Polynomial.Chebyshev.U after the exact index/argument transform. Avoid the misleading name collision with the upstream U in the open PR.

### E03 trace_add
Planned type:
  theorem trace_add (m n : ℕ) (c : ℤ) (hn : n ≤ m) :
    V (m+n) c + V (m-n) c = V m c * V n c

Proof donor: Polynomial.Chebyshev.C_mul_C and E00.

### E04 trace_difference
Planned type:
  theorem trace_difference (m n : ℕ) (hn : n ≤ m) (c : ℤ) :
    V (m+n) c - V (m-n) c =
      (c^2-4) * lucasU m c * lucasU n c

This is the key exact factorization. It needs a second-kind recurrence proof; C_mul_C alone is not enough.

### E05 iteration_trace
Planned type:
  theorem iteration_trace (a s0 c : ℤ) (i : ℕ)
    (hseed : s0 = V a.natAbs c) :
    OMA.S_mo_428490.S a s0 i =
      V (a.natAbs^(i+1)) c

Then specialize (a,s0,c)=(±2,7,3),(±3,52,4).

## Layer 1 — Exact arithmetic reduction of the public test

### E10 N_signed_formula
Four exact theorems:
  N_pos_two_eq
  N_neg_two_eq
  N_pos_three_eq
  N_neg_three_eq

Statements as natural casts:
  N 2 p = ((2^p+1)/3 : ℕ)
  N (-2) p = ((2^p-1) : ℕ)
  N 3 p = ((3^p+1)/4 : ℕ)
  N (-3) p = ((3^p-1)/2 : ℕ)
under p odd (and p prime where needed).

### E11 idx_signed_formula
Four public-index reductions, retaining the exact upstream idx:
  idx 2 p = 2 or 4 according to p mod 4
  idx (-2) p = 2 or 0 according to p mod 4
  idx 3 (N 3 p) = 3 or 5 according to p mod 4 / N mod 4
  idx (-3) (N (-3) p) = 3

### E12 discriminant_coprime
Prove:
  Nat.Coprime (N 2 p).natAbs 5
  Nat.Coprime (N (-2) p).natAbs 5
  Nat.Coprime (N 3 p).natAbs 12
  Nat.Coprime (N (-3) p).natAbs 12

These are required to cancel the fixed discriminant from the trace difference. Do not conflate this with coprimality of the two Lucas factors.

### E13 public_test_iff_lucas_product
For each signed base, prove the exact equivalence:
  OMA.S_mo_428490.test a s0 c m p
    ↔ (N a p).natAbs ∣
        (lucasU A c * lucasU B c).natAbs
where A=(b^p+k)/2 and B=(b^p-k)/2 with the appropriate exact parity/index values.
If working over ℤ instead of ℕ, state the equivalent integer divisibility explicitly.
This is the interface used by all four WX endpoints.

## Layer 2 — Generic prime-local quadratic unit

Use a generic theorem parameterized by q prime, c : ZMod q, and D=c²-4 ≠ 0.

### E20 quadraticTraceUnit
Construct in AlgebraicClosure (ZMod q) an element t such that:
  t + t⁻¹ = c
  t ≠ 0
  t - t⁻¹ ≠ 0
  t² - c*t + 1 = 0

Construction: choose a square root of c²-4 and set t=(c+sqrt(D))/2. The condition q>2 makes 2 invertible; D≠0 gives distinct roots.

### E21 quadratic_frobenius_action
Prove the two cases:
  t^q=t       if LegendreSym(D,q)=1
  t^q=t⁻¹     if LegendreSym(D,q)=-1

A useful pattern exists in MersenneShortenedHarness.local_order_restriction, which constructs reciprocal roots in an algebraic closure and uses Frobenius. That theorem is specialized to the dyadic traceIter recurrence and must not be imported as if it were the generic result.

### E22 quadratic_unit_order_bound
Planned type:
  orderOf (quadraticTraceUnit q c) ∣ q-1
    OR orderOf (quadraticTraceUnit q c) ∣ q+1

Then package the sign as q - χ only after a Lean-safe definition of χ and proof that χ∈{±1}.

### E23 lucas_zero_iff_order
For every n:
  lucasU n c = 0 in ZMod q
    ↔ (quadraticTraceUnit q c)^(2*n)=1
    ↔ orderOf (quadraticTraceUnit q c) ∣ 2*n

This requires q∤D; it does not imply order∤n. Do not add that false exclusion.

### E24 local_test_iff_order_alternative
Derive:
  orderOf t ∣ M-k OR orderOf t ∣ M+k
from the exact product test at q, and prove the converse local trace congruence. Keep prime-power lifting out of this prime-field theorem.

## Layer 3 — Reverse implication (not the public target)

### E30 prime_implies_test_generic
Prove the Frobenius trace argument for prime N.

### E31 legendre_eval_signed_base
Four exact quadratic-character evaluations:
  (5/N(+2,p))
  (5/N(-2,p))
  (12/N(+3,p))
  (12/N(-3,p))

### E32 prime_implies_test_four_cases
Assemble E30/E31 and prove all four Prime(N) -> Test implications.
Classification: BX-R, on-paper derivation exists; native Lean endpoint and axiom audit still pending.
This layer does not close MO-428490.

## Layer 4 — Global composite exclusion

### E40 lucasU_strong_divisibility
Prove:
  gcd(lucasU A c, lucasU B c) = lucasU (gcd A B) c
for c=3 and c=4, or generic P=c,Q=1 with the exact nondegeneracy hypotheses.

### E41 small_index_coprime
Prove gcd(N,U_k)=1 for each k>0 family and each p>31 prime. Explicitly separate:
  - discriminant cancellation gcd(N,D)=1;
  - cross-factor gcd(N,gcd(U_A,U_B))=1.
They are distinct claims.

### E42 lucas_product_prime_power_allocation
From N|U_A*U_B and gcd(N,gcd(U_A,U_B))=1, derive coprime N_A,N_B:
  N_A*N_B=N
  N_A|U_A
  N_B|U_B
and show each q^e||N is assigned wholly to one factor.
This does not imply N prime; it is only a decomposition endpoint.

### E43 mersenne_zero_index_square_case
Separate a=-2, p≡3 mod4:
  A=B and N|U_A².
Need a direct order/valuation argument; E40/E42 do not solve this case.

### WX1 mersenne_composite_exclusion
Prove both p mod4 branches of the a=-2 implication.
Investigate reuse of Mathlib.NumberTheory.LucasLehmer's minimum-prime-factor and quadratic-algebra argument, plus MersenneShortenedHarness.signed_divisor_exclusion. No direct equivalence to the public recurrence has been proved.

### WX2 wagstaff_composite_exclusion
Prove both p mod4 branches for a=+2. Need to exclude nontrivial coprime allocation and prime-power splitting.

### WX3 base3_wagstaff_composite_exclusion
Prove both p mod4 branches for a=+3. Use c=4 and D=12.

### WX4 base3_repunit_composite_exclusion
Prove the a=-3 branch. Use c=4 and its fixed k=3 index.

### E49 large_exponents
Assemble WX1-WX4 into OMA.R_mo_428490_R1.H2.
The upstream public theorem is then obtained from existing H1 and H2.

## Layer 5 — Verification endpoints (not run)

### E50 NativeBuild
Build only on authorized native E workers; no assistant-local Lean/Lake/kernel execution.

### E51 AxiomAudit
For every newly introduced public endpoint and final OMA.S_mo_428490.main, inspect transitive #print axioms.
Allowed set only:
  propext
  Classical.choice
  Quot.sound

### E52 UpstreamRecheck
Recheck main, pending PR #322268 and #323056, and any newly opened solution PRs before submission.

## Existing source donors and their limits

1. Polynomial Chebyshev:
   C_mul, C_mul_C, C_add_two, U_add_two.
   Exact types inspected in the source file above.
2. Lucas-Lehmer:
   LucasLehmer.lucas_lehmer_sufficiency,
   LucasLehmer.lucas_lehmer_necessity,
   LucasLehmer.order_ω, LucasLehmer.order_ineq.
   The standard sufficiency theorem proves the Mersenne residue criterion, not the current four trace tests.
3. Lucas primality:
   lucas_primality, reverse_lucas_primality, lucas_primality_iff.
   Requires a primitive-order witness not supplied directly by this test.
4. Mersenne shortened harness:
   traceIter_pair, local_order_restriction, signed_divisor_exclusion, shortened_sound.
   The local order theorem is for x↦x²−2, not generic c=3 or c=4.
5. Universal Prime Monster:
   polynomial-image/circuit-complexity bounds only; no direct Lucas primality donor.

No source theorem axiom dependencies have been audited in this prebuild. The above are source-type inspections only.

## Status
- Planned Lean endpoint inventory: prepared.
- Native source donors: identified and type-inspected where listed.
- Native compilation: not run.
- Axiom audit: not run.
- Reverse implication: B-Tier on-paper only.
- Public Test -> Prime: unresolved.
- Counterexample: none found in bounded searches.

Remaining WX endpoints: 4


## E13 — Generic exact public-test equivalence (source candidate added)

Candidate declaration:
  OMA.MO428490_Prelean_Layer1.public_test_iff_lucas_product

Exact interface:
  test a s0 c m p ↔ (n:ℤ) ∣ lucasU A c * lucasU B c

Required witnesses:
  seed: s0 = V |a| c
  power: |a|^(p-1+1)=M
  index: idx a m=k
  split: A+B=M and A-B=k, B≤A
  quotient: N a p=(n:ℤ)
  discriminant: IsCoprime (n:ℤ) (c²-4)

The proof composes iteration_trace, V_trace_difference, and Int.ModEq
divisibility, then cancels the discriminant. It is generic in a and
does not alter the public definition.

Status: source candidate only; no native compilation or axiom audit.
The four signed-base instantiations still need explicit witness proofs.


## E20 — Algebraic-closure quadratic trace unit (source candidate added)

Source:
  MO428490_Prelean_QuadraticUnit.lean

Candidate declarations:
  tracePolynomial
  traceUnit
  traceUnit_isRoot
  traceUnit_sq
  traceUnit_ne_zero
  traceUnit_trace
  traceUnit_ne_inv

Native dependencies inspected:
  Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
  Mathlib.FieldTheory.IsAlgClosed.Basic
  IsAlgClosed.exists_root
  AlgebraicClosure.instField
  AlgebraicClosure.isAlgClosed

The construction chooses a root of X²-cX+1 in the algebraic closure,
proves t≠0, derives t+t⁻¹=c, and proves t≠t⁻¹ when c²≠4.
This is generic for a field K; specialize K=ZMod q.

This only constructs the local quadratic trace unit. It does NOT yet
prove the Frobenius dichotomy or order bound q−χ. Those are E21/E22.
Source candidate only; no native compilation or axiom audit.


## E21–E24 — Finite-field Frobenius/order donor refinement

Exact native source inspected:
  LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/FieldTheory/Finite/Basic.lean
  LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/GroupTheory/OrderOfElement.lean

Relevant declarations and types:
  FiniteField.frobeniusAlgHom :
    R →ₐ[K] R
  FiniteField.coe_frobeniusAlgHom :
    ⇑(frobeniusAlgHom K R) = (· ^ Fintype.card K)
  FiniteField.frobeniusAlgEquivOfAlgebraic :
    Gal(L/K)
  FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic :
    orderOf (frobeniusAlgEquivOfAlgebraic K L) = Module.finrank K L
  orderOf_dvd_iff_pow_eq_one :
    orderOf x ∣ n ↔ x^n=1

For K=ZMod q, the intended route is:
1. Work in the finite simple extension K⟮t⟯, not the full infinite algebraic closure.
2. Prove [K⟮t⟯:K] is 1 or 2 from X²-cX+1.
3. Use the Frobenius algebra automorphism and its order (= extension degree).
4. Degree 1 gives t^q=t and t^(q-1)=1.
5. Degree 2 gives the nontrivial conjugate t^q=t⁻¹ and t^(q+1)=1.
6. Identify degree 1 versus 2 with the quadratic character of D=c²-4.
7. Convert t^(q±1)=1 to orderOf t ∣ q±1.

This route avoids trying to treat the whole algebraic closure as a finite
field. The full algebraic closure is infinite, so applying a finite-field
cardinality theorem directly to it would be invalid.


### E21 — Frobenius root-pair and order bound (source candidate added)

Source:
  MO428490_Prelean_QuadraticUnit.lean

Candidate declarations:
  tracePolynomial_factor
  tracePolynomial_root_eq_or_inv
  frobenius_traceUnit_eq_or_inv
  traceUnit_order_dvd_card_sub_one_or_add_one

The first two establish that the quadratic polynomial factors as
(X-C t)(X-C t⁻¹), and every root is one of that reciprocal pair.
The finite-field Frobenius algebra homomorphism fixes coefficients from
the base field and sends x to x^(#K). Applying it to t's quadratic
equation shows Frobenius(t) is one of t,t⁻¹. The order theorem then
gives orderOf(t) | #K−1 or orderOf(t) | #K+1.

This is the generic split/nonsplit alternative. The remaining E21 task
is to identify which branch occurs from the Legendre symbol of D=c²−4,
and E22 must specialize #K=q and encode q−χ exactly.
All declarations are source candidates only; no native compilation.


### E20/E21 source expansion

Updated source:
  MO428490_Prelean_QuadraticUnit.lean

Additional candidate declarations:
  tracePolynomial_factor
  tracePolynomial_root_eq_or_inv
  frobenius_traceUnit_eq_or_inv
  traceUnit_order_dvd_card_sub_one_or_add_one

The first pair identifies both roots as t and t⁻¹. The Frobenius
algebra homomorphism over a finite base field preserves the quadratic
equation and hence permutes this root pair. Its action yields the
generic q−1/q+1 order alternative. The remaining character step must
identify split versus nonsplit from LegendreSym(D,q).


## E23 — Lucas-zero / multiplicative-order equivalence (source candidate added)

Updated source:
  MO428490_Prelean_QuadraticUnit.lean

Candidate declarations:
  lucasTraceU
  lucasTraceU_zero
  lucasTraceU_one
  lucasTraceU_step
  lucasTraceU_eq_binet
  lucasTraceU_zero_iff_pow_eq_one
  lucasTraceU_zero_iff_order_dvd

The Binet formula is
  U_n(c) = (t^n - (t^n)^(-1)) / (t - t^(-1)).
With t≠0 and t≠t⁻¹, it yields
  U_n(c)=0 ↔ t^(2*n)=1 ↔ orderOf(t) ∣ 2*n.
The final specialization maps c∈ZMod q into AlgebraicClosure (ZMod q).
This is a local prime-field criterion; it says nothing about lifting
divisibility from q to q^e.
Source candidate only; no native compilation.


## E24 — Prime-local Lucas-product/order alternative (source candidate added)

Candidate declaration:
  local_lucas_product_zero_iff_order_alternative

For q prime, c∈ZMod q, and c²≠4, it states:
  U_A(c) * U_B(c) = 0 in AlgebraicClosure(ZMod q)
    ↔ orderOf(t) | 2A OR orderOf(t) | 2B.

The proof is the field zero-product dichotomy plus E23 for each factor.
Combined with A+B=M and A−B=k, this is the exact local order
alternative:
  orderOf(t) | M+k OR orderOf(t) | M−k.
This is prime-local only and does not lift q-divisibility to q^e.
Source candidate only; no native compilation.


## E22 — Legendre branch selector: native endpoint route

Additional source donors inspected:
- Mathlib.NumberTheory.LegendreSymbol.Basic
  - legendreSym.eq_one_iff
  - legendreSym.eq_neg_one_iff
  - legendreSym.eq_zero_iff
- Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
  - IntermediateField.adjoin.finrank
  - IntermediateField.finrank_adjoin_simple_eq_one_iff
  - minpoly.degree_dvd
- Mathlib.FieldTheory.Finite.Basic
  - FiniteField.frobeniusAlgEquivOfAlgebraic
  - FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic

For q odd and D=c²−4≠0:
1. LegendreSym.eq_one_iff converts χ=1 into a square root of D in ZMod q.
2. The quadratic formula then gives both roots of X²−cX+1 in the base field; Frobenius fixes t, so order divides q−1.
3. LegendreSym.eq_neg_one_iff gives D nonsquare; the quadratic has no base-field root and is irreducible of degree 2.
4. The simple extension generated by t therefore has degree 2. Frobenius has order 2 on this extension and must send t to its other conjugate t⁻¹; hence t^(q+1)=1.

Formalization must explicitly prove the quadratic formula/irreducibility bridge and identify the Frobenius restriction with the finite-simple-extension automorphism. Do not infer this branch merely from the q−1/q+1 disjunction.


## E24 — Exact M±k order formulation

The quadratic-unit source now also contains:
  local_lucas_product_zero_iff_order_Mk

Given A+B=M, A−B=k, and B≤A, this converts the two doubled
indices 2A and 2B into M+k and M−k. This is the exact requested
prime-local alternative, still conditional on q prime and q∤D.


## Native donor precompile target (precompile-only; no theorem attempt)

An import-only module was added:
  NativeImports/MO428490.lean

It checks the exact native Chebyshev C/S, Lucas–Lehmer, Lucas-primality,
finite-field Frobenius, multiplicative-order, Legendre-symbol, and
intermediate-field degree declarations required by the later E00–E24
attachments. It introduces no theorem declarations and imports none of
the MO-428490 candidate proof files.

Opt-in Lake library: NativeImports
Named target: +NativeImports.MO428490:leanArts
Package: Irrationality-operator
Toolchain: Lean 4.33.0
Source commit with the module and target registration:
  77f584b93369fa606eb83c2adc2fb6d337da718d
Assigned worker: leaner-e-04

Classification is PRECOMPILE_ONLY. A successful build only establishes
that these donor imports are available in the compatible native cache; it
does not verify a MO-428490 endpoint, alter the four WX obligations, or
authorize target submission. Native execution and cache receipt remain
UNKNOWN until request-bound worker diagnostics are available.


## c=4 native Pell/Lucas pre-Lean bridge

Source:
  MO428490_Prelean_Pell.lean

Candidate declarations:
  lucasU4
  pell_yn_four_step
  lucasU4_eq_pell_yn
  pell_yn_gcd_dvd
  lucasU4_gcd_dvd

The c=4 Lucas-U recurrence is identified with Pell.yn for Pell parameter
a=2. The current gcd result proves only U_gcd(m,n)(4) divides the gcd
of U_m(4),U_n(4). The reverse divisibility is still needed for the full
strong-divisibility theorem; do not promote this partial result to BX.

The import-only native donor module also corrected the actual
Lucas-Lehmer quadratic algebra namespace to LucasLehmer.X.*.
Replacement precompile request #08 pins source commit
7acb30a6ce79f7976bf830641ac7428b3e6f26c0 and has publication/read-back
acknowledgement. Execution remains UNKNOWN.


## c=4 strong-divisibility Euclidean reduction — next bridge

The current Pell proof-source candidates are:
  lucasU4_eq_pell_yn
  pell_yn_dvd_multiple
  pell_yn_coprime_xn_multiple
  pell_yn_euclidean_decomposition
  pell_yn_gcd_dvd
  lucasU4_gcd_dvd

The quotient/remainder identity
  Y_n = X_(m*(n/m))*Y_(n%m) + Y_(m*(n/m))*X_(n%m)
and the coprimality
  Coprime(Y_m, X_(m*(n/m)))
are now explicit. Together with Y_m | Y_(m*(n/m)), these should yield
gcd(Y_m,Y_n)=gcd(Y_m,Y_(n%m)); then Nat.gcd.induction closes the
reverse divisibility and full strong-divisibility identity.

The Euclidean gcd/coprime native donors are attached in
NativeImports.MO428490 and included in precompile request #09.
The final reduction theorem remains a source task, not a closed endpoint.


## E22a — Exact Legendre/discriminant branch pre-Lean

Created:
  MO428490_Prelean_Legendre.lean

Candidate declarations:
  discriminant_legendre_eq_one_iff_isSquare
  discriminant_legendre_eq_neg_one_iff_not_isSquare
  discriminant_legendre_cases

For q prime, a∈ℤ and D=(a:ZMod q)^2−4:
  legendreSym q (a²−4)=1 ↔ IsSquare D, provided D≠0;
  legendreSym q (a²−4)=−1 ↔ ¬ IsSquare D;
  if D≠0, the symbol is exactly +1 or −1.

This directly instantiates native:
  legendreSym.eq_one_iff
  legendreSym.eq_neg_one_iff
  legendreSym.eq_one_or_neg_one

The native declarations were already present in NativeImports.MO428490,
so no additional precompile request or import change was necessary.
This closes only the character-to-square classification wrapper.
The separate quadratic formula, polynomial splitting/irreducibility,
and Frobenius action on the chosen root remain open. No WX is discharged.
Source candidate is uncompiled and unaudited.


## Legendre wrapper signature correction

The +1 branch now explicitly constructs the nonzero residue hypothesis
required by the native legendreSym.eq_one_iff theorem before invoking
it. This repairs a source-level omission in the earlier candidate.
The wrapper remains uncompiled; the correction is not a Lean PASS.

The Vieta root-pair operators are already included in the donor precompile
module and were submitted under request #15. The Legendre proof-source
edit does not change the precompile target.


## Split quadratic formula / Vieta root-pair candidate

Created:
  MO428490_Prelean_QuadraticFormula.lean

Candidate endpoints:
  reciprocal_quadratic_aroots_of_discriminant
  reciprocal_quadratic_root_product

For fields K⊂L with 2 invertible and s²=c²−4, this uses the native
aroots Vieta iff theorem to identify the mapped roots as
(c+s)/2 and (c−s)/2. Their sum is c and product is 1, giving the
reciprocal pair. This supplies the explicit square-discriminant root
construction. It does not yet identify the arbitrarily selected
traceUnit with a particular root, nor does it prove the nonsplit
Frobenius branch. Source is uncompiled and not BX.

The required native Vieta operator was already attached in
NativeImports.MO428490 and precompile request #15; no new precompile
request was needed.


## Split-discriminant Frobenius fixed-root bridge

Created:
  MO428490_Prelean_FrobeniusSplit.lean

Candidate endpoints:
  tracePolynomial_factor_of_discriminant_square
  traceUnit_eq_splitRoot_or
  frobenius_fixes_split_roots
  frobenius_fixes_traceUnit_of_discriminant_square
  frobenius_fixes_traceUnit_of_isSquare_discriminant

For s²=c²−4, the roots (c±s)/2 are explicitly constructed, shown
reciprocal, and used to factor X²−cX+1. The selected traceUnit is
shown to equal one of them. Frobenius fixes both because each is in
the embedded base field. This closes the split branch's selected-root
identification as a source candidate, conditional on IsSquare(D).

This does not address the nonsplit branch. No Lean compilation or axiom
audit has occurred; the candidate is not BX. It uses existing donor
imports, so no additional precompile request was needed.


## Nonsplit Frobenius inversion and exact q+1 branch

Created:
  MO428490_Prelean_FrobeniusNonsplit.lean

Candidate endpoints:
  frobenius_fixed_mem_range
  tracePolynomial_root_not_in_range
  frobenius_sends_traceUnit_to_inv_of_nonsquare
  traceUnit_order_dvd_card_add_one_of_nonsquare

The key finite-field descent uses X^(#K)-X: its roots over K are
exactly K, it splits over K, and Splits.mem_range_of_isRoot places
every root in the algebraic closure inside the base-field image.
A nonsquare discriminant excludes base-field roots of X²−cX+1.
Therefore Frobenius cannot fix traceUnit; as it permutes the reciprocal
root pair, it must send traceUnit to traceUnit⁻¹. This gives ord(t)|q+1.

The split bridge also now includes
traceUnit_order_dvd_card_sub_one_of_isSquare, giving ord(t)|q−1.

## Exact Legendre-indexed local order theorem

Created:
  MO428490_Prelean_OrderByCharacter.lean

Candidate:
  traceUnit_order_legendre_cases

For q prime and D=(a:ZMod q)²−4≠0, it combines the Legendre branch
classification with the split/nonsplit Frobenius results:
  (D/q)=+1 ⇒ ord(t)|q−1
  (D/q)=−1 ⇒ ord(t)|q+1.
This is the requested q−Legendre(D,q) local order result in its
two-case form. Source remains uncompiled and unaudited.


## Exact local order bridge normalization

The combined Legendre theorem rewrites the algebraic-closure base-field
cardinality through ZMod.card so the final divisibility is stated with q,
not Fintype.card (ZMod q). It also explicitly assumes
NeZero (2 : ZMod q), matching the odd-prime local factors required by
the public arithmetic setting. Source remains uncompiled.


## Index-gcd and prime-power allocation

Created:
  MO428490_Prelean_FactorAllocation.lean
  MO428490_Prelean_PrimePowerAllocation.lean

The split indices satisfy gcd(A,B)|gcd(M,k). For c=3 and c=4,
the existing strong-divisibility candidates identify the common
Lucas-factor gcd as U_gcd(A,B)(c). This isolates the remaining
coprimality obligation to a Lucas term at an index dividing gcd(M,k).

The prime-power allocation candidate proves:
  Coprime(x,y) → p^e|(x*y) → p^e|x ∨ p^e|y
by induction on e using native
Nat.succ_dvd_or_succ_dvd_of_succ_sum_dvd_mul.

Both new files remain uncompiled and unaudited. No WX endpoint is
promoted. The native donor theorem was submitted separately under
precompile request #21.
