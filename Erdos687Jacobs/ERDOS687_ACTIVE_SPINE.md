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

[
\texttt{erdos687\_maier\_pomerance\_of\_parent}
]

maps this parent estimate to the all-(\varepsilon) Maier–Pomerance statement. The stronger child (Y(x)=O(x\log^2x)) is optional and is not on the active spine.

## 2. Spine graph

```text
CX / standard arithmetic inputs
  |-- arbitrary-prime initial survivor lower bound (explicit source theorem)
  |-- PNT + Mertens product
  |
  v
D12: UNIFORM SURVIVOR OCCUPANCY / FIRST-REMOVAL ESTIMATE [WX]
  |   For every prior arbitrary residue assignment and each next prime p:
  |     |R_p| <= |S_{p-1}|/p + e_p
  |   with the weighted error summable against the remaining Mertens product.
  |
  v
D16: multiplicative first-removal recurrence [AX]
  |
  v
positive final survivor at N = x log^2(x)(loglog x)^C
  |
  v
D05: selected LeftToSolve parent estimate [terminal consequence of D12]
  |
  v
Lean-verified parent-to-Maier–Pomerance reduction [native PASS]
  |
  v
Erdős 687 target
```

**Active primitive WX count: 1.** D05 is the terminal goal served by D12, not a second independent analytic obligation.

## 3. Exact recurrence and required error budget

Let (S_i=S_{i-1}\setminus R_i). If

[
|R_i|\le \frac{|S_{i-1}|}{p_i}+e_i,
]

then the exact recurrence gives

[
|S_m|\ge |S_0|\prod_i\left(1-\frac1{p_i}\right)
-\sum_i e_i\prod_{j>i}\left(1-\frac1{p_j}\right).
]

Thus it suffices to prove

[
\sum_i e_i\prod_{j>i}\left(1-\frac1{p_j}\right)
<
c|S_0|\prod_i\left(1-\frac1{p_i}\right)
]

for some fixed (c<1). PNT/Mertens evaluate the prime count and product. They do not prove the occupancy estimate D12.

## 4. Provider shelf — not independent WX endpoints

These are alternative proof providers or exact reformulations of D12. They must not be counted as separate primitive obligations unless a later derivation proves one is genuinely independent.

| Endpoint | Role | Status |
|---|---|---|
| D15 periodic-to-short-interval transition | CRT provider for D12 | open provider |
| D21 shifted survivor energy/variance | pair-correlation provider for D12 | open provider |
| D35 short-shift autocorrelation discrepancy | autocorrelation form of D21 | open provider |
| D42 weighted gcd large-sieve | Fourier provider for D35 | open provider |
| D47 blockwise CRT | alternative provider | not selected |
| D55 rectangular CRT row error | finite identity donor | AX |
| D57–D59 rectangle error audit | quantitative limitation/provider design | AX / candidate |
| D60/D62 sifted-sequence PNT | top-level restatement of D12 | equivalent formulation |
| D67 moving-root survivor cell | local CX-assisted lemma | conditional side result |
| D68 complementary-prime-class gap | limitation of D67 | exact scope audit |

## 5. Moving-prime side branch

The FRONTIER_WITNESS moving theorem supplies special prime roots in one progression (r\equiv1\pmod q), with (q=M^k\le(\log X)^A). Taking (A>1) improves the ratio of the cited initial survivor lower bound to the selected root-family count. This yields D67 conditionally.

It does **not** control all primes (z<p\le x): the selected root family is only one progression/subfamily. D68 records the complementary-prime obstruction. Therefore D67 is not a replacement for D12 and is not on the terminal spine.

## 6. R2 packing side branch

The exact R2 packing identity rewrites the obstruction as a linear excess-occupancy budget. Pair-label uniqueness alone is insufficient. R2.H1 can be supplied conditionally by the cited survivor theorem, but R2.H2 is the same large-prime occupancy problem in a packing formulation. Keep R2 as a cross-check, not the primary spine.

## 7. Evidence ledger

- D10, D11, D14, D16, D17, D19, D20, D22–D25, D28–D31, D33–D41, D43–D46, D49–D55, D57–D58, D63, D65, D67–D68: paper-level finite identities or conditional deductions as described in the B-Tier register; **not native-verified merely by this classification**.
- Parent-to-target Lean reduction: native Leaner-01 PASS, run [51697427400](https://github.com/randogelist/test/actions/runs/51697427400).
- FRONTIER_WITNESS moving arithmetic: source states its Siegel–Walfisz and translated two-form-sieve inputs explicitly; its README reports the combined moving target has not yet completed a successful native check. Do not mark the moving theorem unconditionally Lean-verified.
- No proof of D12 exists in the current register.
- Prepared source, AX classification, conditional CX derivation, native work PASS, final certification and publication are distinct evidence states.

## 8. Promotion rule

D12 moves WX→BX only after a complete on-paper derivation of the uniform occupancy estimate with the weighted error budget. The project becomes A-Tierable only when no active WX remains. A-Tierability is not Lean verification. The first conditional-formal-closure signal requires a kernel-checked Lean theorem with explicit CX assumptions and a finished authorized worker result.


## 9. Conditional Lean closure prepared

New module:
  Erdos687Jacobs/Spine/ConditionalClosure.lean
Package-root theorem:
  Erdos687Jacobs.ERDOS687_D12_CONDITIONAL_CLOSURE

The explicit input structure is:
  Spine.D12Input
with fields:
  bound : Nat -> Nat
  survivors : UniformSurvivorCertificate bound
  growthExponent : Real
  growthExponent_nonneg : 0 <= growthExponent
  growth : (bound : Real) =O[x -> x log(x)^2 log(log x)^C]

The finite certificate states, for every x>=2 and every assignment a of
one forbidden residue at each prime p<=x, there exists i with
  1 <= i <= bound(x)
and
  i % p != a(p) % p
for every p<=x.

The Lean source proves the formal chain:
  D12 finite survivor certificate
    -> no interval of length >= bound(x) is covered
    -> Problem687.Y(x) <= bound(x)
    -> LeftToSolve.ERDOS687_R1_H1
    -> LeftToSolve.ERDOS687_MAIER_POMERANCE.

The last implication reuses the already existing
erdos687_maier_pomerance_of_parent theorem. The new source contains no
axiom, sorry, or hidden assumption; D12 is a theorem parameter through
the structure, i.e. an explicit CX input.

Important evidence boundary:
  This is a prepared conditional closure, not a native Lean PASS.
  It formalizes the finite-witness endpoint of D12. It does not prove
  the per-stage occupancy inequality or derive the finite certificate
  from the local e_p budget inside Lean yet. That analytic derivation
  remains the mathematical content of D12 and must not be described
  as solved by the wrapper theorem.
  Native Leaner-01 compilation has not been submitted or observed.
