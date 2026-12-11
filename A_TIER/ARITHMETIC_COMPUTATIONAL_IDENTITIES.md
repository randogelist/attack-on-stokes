# Arithmetic first-hit, prime-root, Collatz, and odd-zeta identity atlas

**Branch:** `main`  
**Classification:** `STATIC_STRONG_IDENTITY_ADDENDUM`  
**Inspected source through:** `d32ec48a6430435a1336c5ee74fd779409e5b92a`  
**Project goal:** unchanged — `MMSM_ALL_DIMENSIONS_BOTH_DOMAINS`  
**Evidence status:** mixed and explicitly itemized. Some prime-root declarations
have exact historical native work-pass evidence; the current documentation and
other prepared sources are not thereby certified. No database admission or
compiled theorem-binary publication is inferred.

This addendum records exact finite and countable arithmetic encodings that are
stronger than ordinary one-way reductions. It keeps three distinct notions
separate:

```text
exact reversible encoding;
conditional closure from a certificate;
unproved existence of a certificate or asymptotic provider.
```

---

# 1. Exact GP first-hit encoding of `Nat.minFac`

Source:

```text
attack-on-primes/MinFacGP.lean
```

For an integer `N`, define the nontrivial-divisor predicate

```lean
DivisorHit N q := 2 ≤ q ∧ q ∣ N
```

and the real diagonal

```lean
gpDiagonal N q := if DivisorHit N q then 1 else 0.
```

`FirstHit N q` states that coordinate `q` equals one and every earlier
coordinate is zero.

The source proves the exact reversible identity:

```lean
PrimeSeedAdmissibility.MinFacGP.MINFAC_EQ_IFF_GP_FIRST_HIT:
  q = Nat.minFac N ↔ FirstHit N q,
```

under the necessary condition `N ≠ 1`.

The proof uses only:

```text
Nat.minFac N divides N;
Nat.minFac N is prime when N ≠ 1;
every nontrivial divisor is at least Nat.minFac N.
```

This is not a probabilistic analogy: the first nonzero coordinate is exactly the
least factor.

The Mersenne specialization is:

```lean
PRIME_STEP_EQ_IFF_GP_FIRST_HIT:
  q = primeStep p ↔ FirstHit (mersenne p) q.
```

The fixed record-seed endpoints are:

```lean
RECORD_SUCCESSOR_EQ_IFF_GP_FIRST_HIT
RECORD_SUCCESSOR_GP_FIRST_HIT
RECORD_SUCCESSOR_GP_READOUT.
```

The fixed-seed theorem does not consume `RECORD_SEED_IS_PRIME`.

Limitations:

```text
the encoding does not evaluate Nat.minFac;
it does not reduce divisibility-testing complexity;
it does not turn a first-hit statement into a short certificate by itself;
it introduces no arithmetic or spectral axiom.
```

---

# 2. Prime-step order and growth structure

For an odd prime input `p`, the selected successor is

```text
F(p) = minFac(2^p - 1).
```

The verified seed spine supplies the structural facts:

```text
F(p) is prime;
ord_{F(p)}(2) = p;
2p divides F(p)-1;
F(p) ≥ 2p+1.
```

Equality of two selected successors therefore implies equality of their prime
inputs, by comparing the multiplicative order of two at the common successor.
This injectivity is the key cancellation law behind the prime-root
classification.

Iteration also satisfies the exponential lower bound

```text
F^[n](r) + 1 ≥ 2^n (r + 1).
```

This controls growth along one chain. It does not assert that `F` preserves the
order of distinct inputs.

---

# 3. Exact prime-root decomposition

Primary sources:

```text
attack-on-primes/PrimeRootDecomposition.lean
attack-on-primes/PrimeRootInfinitude.lean
attack-on-primes/PRIME_ROOT_THEOREM.md.
```

Let:

```text
OddPrime  = primes q with q ≥ 3;
nonroots  = F(OddPrime);
roots     = OddPrime \ nonroots.
```

Define

```text
fromRootDepth(r,n) = F^[n](r).
```

The main exact theorem is:

```lean
fromRootDepth_bijective :
  Function.Bijective fromRootDepth.
```

It yields the equivalence:

```lean
primeRootEquiv : (PrimeRoot × Nat) ≃ OddPrime.
```

and the literal unique decomposition:

```lean
prime_root_unique_decomposition:
  every odd prime q has a unique pair (root, depth)
  with primeChain root depth = q.
```

Consequences:

```text
every odd prime has exactly one root and one depth;
each root generates an infinite chain;
chains from distinct roots are disjoint;
predecessor descent terminates because each predecessor is smaller.
```

This is an exact partition theorem, not an asymptotic density statement.

---

# 4. Exact predecessor criterion and infinitely many roots

For an odd prime `q`, let `m = ord_q(2)`. The exact predecessor test is:

```text
q is a selected nonroot
  ↔ m is an odd prime and F(m) = q.
```

Prime multiplicative order alone is insufficient; the least-factor equality is
essential.

The infinitude module proves that every prime congruent to `3` or `5` modulo
`8` is a root. If such a prime had an odd-prime predecessor, the order of two
would be odd, making two a square modulo `q`, contrary to the supplement to
quadratic reciprocity in those classes.

The source then constructs a new root outside every finite set. For the product
`P` of a finite root set, take `4P-1`; a prime factor at which two is a nonsquare
cannot belong to the original set and is a root.

Named endpoints:

```lean
primeRoots_infinite
exists_primeRoot_gt.
```

No prime-number theorem or sieve estimate is required for infinitude.

---

# 5. Prime-root density frontier

Define the counting functions:

```text
R(X) = roots at most X;
N(X) = selected nonroots at most X;
π_odd(X) = odd primes at most X.
```

The source proves the exact finite partition:

```text
R(X) + N(X) = π_odd(X).
```

It also proves the denominator lower bound and the asymptotic elementary limit
needed to turn a sufficiently strong nonroot count into relative density one.

The conditional capstone is:

```lean
PRIME_ROOT_DENSITY_ONE_OF_SIEVE_BOUND
  (hbound : NonrootSieveCountingBound) :
  R(X)/π_odd(X) -> 1.
```

The explicit input means that, eventually,

```text
N(X) ≤ C X log log X / (log X)^2.
```

The quantitative endpoint

```lean
PRIME_ROOT_DENSITY_ERROR_OF_SIEVE_BOUND
```

gives an eventual error of order

```text
log log X / log X.
```

`NonrootSieveCountingBound` is a proposition definition, not an admitted axiom.
The repository records a classical paper derivation using a uniform two-prime
sieve and a reciprocal-totient sum, but that analytic estimate is not yet a Lean
proof in this package.

The finite combinatorial reduction is theoremic: nonroots up to `X` are bounded
by small selected outputs plus a finite sum of linear-form prime-pair counts.
The remaining work is the uniform analytic bound, not the set-theoretic
reduction.

---

# 6. Prime-root evidence boundary

The combined prime-root source at exact commit

```text
acd8b72d54c21756f0bad28aff9e46cda2dfb06f
```

has a recorded native work pass on `leaner-e-11` for:

```text
unique root/depth decomposition;
infinitely many roots;
finite sieve reduction;
counting partition;
conditional density and error receivers.
```

The reported dependency checks use only standard Lean axioms. The density
conclusion still has the explicit `NonrootSieveCountingBound` premise.

This work pass is not final certification, database admission, or a compiled
binary publication. It also does not verify later edits or this addendum.

---

# 7. Collatz first-return identity at `20 mod 27`

Primary source:

```text
attack-on-collatz/AttackOnCollatz/Constructive27.lean
```

The package's shortcut map and the separately developed first-return map are
proved definitionally identical at the finite-iterate level:

```lean
step_eq_frontier
iterate_eq_frontier
reachesOne_iff_frontier.
```

The root target is:

```lean
AttackOnCollatz.CollatzConjecture :=
  ∀ n > 0, ∃ k, iterate k n = 1.
```

The selected return section is the congruence class `20 mod 27`.

---

# 8. Stable well-founded first-return closure

Let `FirstReturn27 m n` mean that `m` is the next selected-section return from
`n`. The direct theorem is:

```lean
WELLFOUNDED_FIRST_RETURN_27_IMPLIES_COLLATZ:
  bad-orbit capture into 20 mod 27
  + well-foundedness of FirstReturn27
  -> CollatzConjecture.
```

The integrated Monks-style form is:

```lean
MONKS_AND_WELLFOUNDED_FIRST_RETURN_27_IMPLIES_COLLATZ:
  every unbounded positive orbit hits 20 mod 27
  + every nontrivial positive cycle hits 20 mod 27
  + FirstReturn27 is well founded
  -> CollatzConjecture.
```

The two capture clauses eliminate the two possible forms of a bad orbit. The
well-founded relation prevents infinite descent among successive selected
returns.

---

# 9. Generic return-measure hierarchy

The source does not require the target relation itself to be directly proved
well founded. A measure into any well-founded relation suffices:

```lean
RETURN_MEASURE_27_IMPLIES_COLLATZ
MONKS_AND_RETURN_MEASURE_27_IMPLIES_COLLATZ.
```

A specialized lexicographic natural-number measure gives:

```lean
NAT_LEX_MEASURE_27_IMPLIES_COLLATZ
MONKS_AND_NAT_LEX_MEASURE_27_IMPLIES_COLLATZ.
```

This separates two proof tasks:

```text
capture of every bad orbit by the selected section;
strict descent of the chosen phase/depth measure at every first return.
```

Neither task is hidden inside the final conclusion.

---

# 10. Finite Collatz certificate hierarchy

The finite-certificate front doors are:

```lean
FINITE_LEX_RETURN_CERTIFICATE_27_IMPLIES_COLLATZ
MONKS_AND_FINITE_LEX_RETURN_CERTIFICATE_27_IMPLIES_COLLATZ

FINITE_RETURN_CERTIFICATE_27_IMPLIES_COLLATZ
MONKS_AND_FINITE_RETURN_CERTIFICATE_27_IMPLIES_COLLATZ

AFFINE_RETURN_CERTIFICATE_27_IMPLIES_COLLATZ
MONKS_AND_AFFINE_RETURN_CERTIFICATE_27_IMPLIES_COLLATZ.
```

The residue-only certificate contains finite state, rank, and edge data. Its
Boolean checker verifies the listed rank inequalities. The substantive bridge
is still:

```text
every actual first return produces one of the listed finite edges.
```

A valid finite table without that coverage theorem does not prove Collatz.

Historical nested first-return and certificate modules have recorded native
work passes. The integrated root wrapper and aggregate root are separately
source-integrated and were not promoted by those nested passes.

---

# 11. Collatz distribution target is separate

The primary `attack-on-collatz` target is not the constructive first-return
closure. It compares the finite laws of the minimum of integer-started and
prime-started shortcut orbits.

The proposed conditional bound is of the form:

```text
sum_k |P_X(k)-Q_X(k)|
  ≤ C sqrt(log log X / log X).
```

The receiving theorem keeps literal RH, dynamical coupling, prime-window
smoothing, and finite reindexing adapters explicit. Sharp AHVRPNT fixed-test
reconstruction is not silently treated as RH or as the required moving-window
uniform estimate.

The distribution route and the finite-return route are independent auxiliary
tracks.

---

# 12. Uniform odd-zeta admission hypothesis

Primary mathematical register:

```text
attack-on-zeta/calibration/ODD_ZETA_EQUIVALENCE_CHAIN.md
```

For odd `s = 2m+1`, the uniform admission statement asks that for every integer
budget `B ≥ 1`, some finite section `(J,n)` satisfies

```text
B q_{s,J+1,n} δ_{s,J,n} < 1,
```

where `δ` is the positive difference between adjacent rational determinant
roots.

This uniform admission is an ordinary conjectural input. The equivalence chain
does not prove its existence.

---

# 13. Exact rational Gram realization of the odd-zeta cost

Let `H` be the positive Hankel tail Gram matrix and let the adjacent errors be
`e0` and `e1`, with `0 < e1 ≤ e0/2`. Define

```text
R = H - e1 uu^T.
```

The on-paper derivation proves:

```text
1/2 H ≤ R ≤ H;
R is positive definite;
the constrained minimum of R is δ = e0-e1.
```

After scaling by the advanced denominator `q1`, define

```text
Q = q1 R;
γ = q1 δ;
g = u^T Q^(-1) u = 1/γ.
```

This gives an exact rational finite-dimensional Gram realization of the
arithmetic cost.

The construction is section-wise; the matrices need not be nested principal
sections of one infinite matrix.

---

# 14. Exact integer certificate

Writing adjacent reduced fractions as `p0/q0` and `p1/q1`, define

```text
Δ = p1 q0 - p0 q1 > 0.
```

Then:

```text
δ = Δ/(q0 q1)
γ = Δ/q0
g = q0/Δ.
```

The finite admission inequality becomes the exact integer test:

```text
B q1 δ < 1
  ↔ B Δ < q0.
```

Thus a successful section produces a literal negative integer witness

```text
B Δ - q0 < 0.
```

The all-budget quantifier is required for irrationality. One successful finite
budget only excludes denominators up to that budget.

A necessary denominator-growth condition is that the part of `q0` outside its
common divisor with `q1` becomes unbounded. Mere growth of nested denominators
is insufficient.

---

# 15. Exact GGH packet-score identity for odd zeta

Equip the finite block with the rational Hilbert norm induced by `Q` and use
readout `u^T a`. The literal GGH packet score at residual one is:

```text
F_Q(a) = 2 u^T a - a^T(Q+uu^T)a.
```

Its exact maximum is:

```text
σ = g/(1+g)
  = 1/(1+γ)
  = q0/(q0+Δ).
```

For every finite section:

```text
B q1 δ < 1
  ↔ B Δ < q0
  ↔ σ > B/(B+1)
  ↔ there exists a rational packet with score > B/(B+1).
```

Therefore the uniform odd-zeta admission statement is equivalent to cofinal
score saturation:

```text
sup_{J,n} σ_{s,J,n} = 1.
```

Each finite score remains strictly below one.

This is a literal finite GGH score identity for a constructed rational metric
and readout. It is not the native Navier–Stokes graph derivative or residual.
A physical identification would require a separate theorem.

---

# 16. Odd-zeta spectral and exhaustion forms

The mathematical development further associates the finite blocks to a closed
diagonal readout operator. The block functional norm is `g`, and the regularized
score operator has diagonal entries `σ`.

The uniform admission can therefore be presented as:

```text
unbounded readout functional norms;
score operator with spectral edge at one;
defect operator with spectral edge at zero;
cofinal rational score saturation;
integer certificate success for every budget.
```

The note also constructs a monotone rational exhaustion sequence taking the
maximum score over sections up to a finite budget.

These operator and asymptotic forms are B-Tier mathematical derivations. The
prepared Lean modules cover selected finite identities and receivers; the full
infinite operator chain is not claimed as a current certified Lean theorem.

---

# 17. Cross-program non-implications

1. Exact GP first-hit encoding does not compute `Nat.minFac` faster.
2. Prime-root bijection does not imply root density one without the nonroot
   counting estimate.
3. Root infinitude does not imply positive or full relative density.
4. A finite Collatz certificate table does not prove coverage of actual first
   returns.
5. The Collatz distribution target does not prove universal Collatz closure.
6. One odd-zeta budget certificate does not prove irrationality; all budgets are
   required.
7. Odd-zeta GGH score saturation is an arithmetic packet construction, not a
   native NSE GGH realization.
8. Historical native work passes remain bound to their exact source commits and
   theorem targets.

---

# 18. Montgomery and the actual odd-zeta coordinates

These are B-Tier paper identities. Their [proof index](../attack-on-zeta/calibration/MONTGOMERY_ODD_ZETA_IDENTITIES_B-TIER.txt) records all assumptions and the [weight-seven register](../attack-on-zeta-odd/Zeta7Spine/ZETA7_ANALYTICAL_AX_WX_CX_BX_B_TIER.txt) owns the open comparisons.

| Object | Exact identity or bound | Arithmetic consequence |
|---|---|---|
| Undeformed GP and Pearson | \(F_4(P)=C_4(P)+15B_3(P)\operatorname{Tr}(DT^2)=C_4(P)+(128/189)B_3(P)Z_{\rm GP}\), where \(Z_{\rm GP}=\int_0^\infty 2t^6e^{-t}\operatorname{sech}t\,dt\). | Both coordinates read the actual \(\zeta(7)\). |
| Two-shell coefficient | For \(M=100n\), every required section has coefficient rank at least \(95n-6\). The coefficient of \(X\) in the adjacent Euler–Hankel pencil has rank one. | An invertible parameter-independent basis change cannot transfer the adjacent-root certificate to these sections. |
| Two-shell prime valuations | Under putative rationality the outer band \((3M/2,39M/20]\) costs \(81M^2/800+o(M^2)\) in the leading lower bound. | A certified outside-band surplus over the contour rate greater than \(81/800\) proves irrationality using ordinary PNT. |
| Finite Euler seeds | For \(r=7\), uniformly as \(J+M\to\infty\), \(\liminf \log(qU)/(J+M)\ge 7-8\log(1+2^{1/8})>1.10\). | Former Zeta7Spine WX-04 cannot give cofinal coverage. The finite \(D=17\) example survives. |
| GP Hermite–Mellin | At weight seven the logarithmic clearing cost is \(7\psi(q)\). | On the negative Montgomery extremal primes the permitted second-order loss has coefficient strictly below \(7/(2\pi)\). The same-prime Mellin-tail estimate is open. |
| Cofinal twisted KGRH | For each weight, strong KGRH on unbounded factorial moduli forces zero normalized residue at one. Rationality forces residue one on any selected modulus divisible by its denominator. | Direct conditional irrationality for every odd weight. [CX03, BX10 and BX01](../attack-on-zeta-odd/ODD_ZETA_SERIOUS_CANDIDATE/B-Tier.txt#L1438-L1450) |
Strong KGRH itself follows on paper from cyclotomic RH and local boundedness of the cyclotomic zeta translates along the prescribed prime-phase heights. A finite mean-square estimate for the actual twisted prime sums gives an alternative without an RH hypothesis. Both target-specific estimates are open. For the irrationality consequence at weight seven, control on an unbounded set of levels \(L=6^t\) already suffices by the prime-power calculation. See MZ-11 and MZ-12 in the proof index above.

The ζ(7) two-shell estimates close WX-07 and WX-08 on paper. The strongest verified same-minor rates indexed here are −3.91381309389525 on the contour side and −8.05098076 under putative rationality on the prime side. At this fixed tuple, the optimized straight-ray and local class-cost certificates still miss a positive gap by at least 2.41669. The paired-pole estimate in MZ-19 gives a local improvement outside that class. WX-09 remains open. [Proof and certificates](../attack-on-zeta/calibration/ZETA7_WX09_SAME_MINOR_RATE_OBSTRUCTION_B-TIER.txt) · [Separate all-weight denominator certificate through 10^120](../attack-on-zeta/calibration/odd_zeta_denominator_certificate.py)

The weight-seven archive also supplies a primitive Bernoulli–Hankel polynomial family checked through degree eight, the accepted form \(120\zeta(7)-121\), and an exact nonzero factorial carry. The specific value \(\zeta(7)\) excludes all reduced denominators through \(10^{5017}\). [MZ-20 and MZ-21](../attack-on-zeta/calibration/MONTGOMERY_ODD_ZETA_IDENTITIES_B-TIER.txt) · [Independent integer replay](../attack-on-zeta/calibration/zeta7_finite_witness_replay.py)

For the original weight-seven Bernoulli–Hankel pencil, the primitive coefficient denominator has lower growth rate at least \(833/264\). Its sharp Gram decay exponent is \((9/2)\log 2\), strictly smaller. The primitive values grow exponentially on the quadratic scale, which rules out this proposed irrationality criterion. The argument uses the ordinary prime number theorem. [MZ-22 and MZ-23](../attack-on-zeta/calibration/ZETA7_BERNOULLI_HANKEL_MONTGOMERY_B-TIER.txt) · [Local denominator proof](../attack-on-zeta/calibration/release_o_primitive_denominator_lower_bound.txt)

The ordinary two-shell equality branch uses a **positive** excursion at \(3M/2\) and ordinary Riemann RH for the integrated terms. The single-LCM comparison uses a **negative** excursion. The prime-carry criterion instead counts primes passing an additional congruence, as detailed in [the carry bridge](../attack-on-zeta/calibration/ZETA7_AHVRPNT_CARRY_BRIDGE.md).
