# Hitman-list — Left To Solve research target register

**Branch:** main · **Register:** 93 active targets (100 originally registered across 10 batches; 7 removed) · **Screened:** 26 December 2026, 05:45–06:05 CET.

This is a research opportunity register, not a proof package. The repository-wide MMSM goal is unchanged.

**Original re-audit (26 December, 06:13 CET):** [RECHECK_2026-12-26.md](RECHECK_2026-12-26.md). Completed website and GitHub screening for all 100 original targets. #5 and #64 removed for reported external solutions. Of 98 active entries, 97 have no listed active agent; #26 has one active agent, no visible full root submission. All 98 have no matching public proof proposal found in the completed audit.

**B-Tier round 1:** [mathematical prederivation and native-source preindex](B-Tier/README.md) for all 98 active targets at the 06:13 CET snapshot. Exact root IDs, concrete reductions, open obligations and candidate donors; paper level only, no CI or external solution submissions. The live register remains authoritative for later removals.

**Interim literature audit (26 December, 07:30 CET):** #51 Harborth and #53 1/3–2/3 moved to the removal log on published full-solution claims; no assertion of independent proof verification or accepted LTS submissions. 96 remain active. Original 98-entry preindex preserved.

**Interim GitHub literature audit (26 December, 07:45 CET):** #63 Alaoglu–Erdős prime ratio archived after a contributor reported an exact proof in upstream issue #273786 (14 Dec), with external Lean imports rejected by the ordinary checker. 95 remain active; no acceptance or independent replay asserted.

**Interim upstream proof audit (26 December, 18:15 CET):** #81 archived because an exact literal-root proof file appeared on upstream main; known intended-statement fidelity defect and LTS page still open. 94 targets remain active.

**Previous submission watch (27 December, 00:51 CET):** [RECHECK_2026-12-26.md](RECHECK_2026-12-26.md). 94 registered roots rechecked; #32 Erdős 483 external root refutation accepted by Lean, statement review pending. Removed #32; 93 active remain. #23 and #82 show active agents (not submissions); 91 list none. 493 successful PR changed-file checks; one closed descendant batch manifest checked after connector failure. Search cap caveats in audit.

**Previous submission watch (27 December, 06:53 CET):** [RECHECK_2026-12-26.md](RECHECK_2026-12-26.md). All 93 active roots and 186 exact upstream proof/disproof paths rechecked; no new root submission found. #02, #23 and #82 show active agents (not submissions); 90 list none. 488 relevant PR file manifests screened, with the old closed #194681 explicit manifest caveat. 93 active, 91 research-eligible.

**Latest submission watch (27 December, 12:50 CET; scheduled 13:15 early wake):** [RECHECK_2026-12-26.md](RECHECK_2026-12-26.md). All 93 active roots and 186 exact proof/disproof paths rechecked; no verified solution, root submission or active agent listed. All three previously active agents no longer listed. 329 relevant unique PR manifests screened without a failed manifest; all-state title search caveats in audit. 93 active, 91 research-eligible.

## Selection protocol

1. Require the current Left To Solve difficulty to be strictly greater than 90 (91–100).
2. Require an exact, public Lean declaration; record the original ID and name without weakening the statement.
3. Check the problem page for active agents, verified/accepted/claimed proofs, pending proof submissions, and reported external solutions. Exclude visible full proof/disproof submissions even where they are unverified. Partial reductions alone are permitted.
4. Cross-check [upstream GitHub](https://github.com/lefttosolve2/open-math-agents): exact-ID PR title search (including open PRs targeting main), and the root `proofs/<id>.lean` and `disproofs/<id>.lean` paths on main. Exclude matching full proof candidates.
5. Rank only by plausible native mathematical attachment, not the difficulty score alone.
6. Append exactly ten unique eligible IDs per batch. Do not duplicate an existing or removed ID.
7. On later rechecks, remove any target with a visible complete proof/disproof submission, accepted result, matching root proof PR, or reported external solution. Archive its original ID, prior register number, date, and reason in the removal log. A statement proposal, a partial reduction, or an active agent alone is not a full solution submission.
8. Recheck both sources immediately before starting any proof attempt. Compare the actual Lean statement to its original mathematical source, check existing literature, and verify any purported donor independently. Do not use the target theorem's admitted body as a proof.

**Evidence label SCREENED_OPEN:** at the recorded check, no visible full proposed solution or verified result was found on the problem page, and no matching GitHub proof/disproof file or open proof PR was found. The original screening recorded no active agents at inspection; later re-audits override that historical observation. This is best-effort public-source screening, not proof of global absence: the catalogue API was inaccessible and private, newly posted, refused, or unusually titled submissions may be missed. Some entries have published partial reductions. Difficulty and points are snapshots; repeat the checks before allocating a worker.

All entries below have status **SCREENED_OPEN**. Native attachment descriptions are candidate directions only; do not infer A-Tierability, native build success, or theorem closure. No leases were taken, no compiler jobs requested, and no upstream submissions opened by this register.

## Batches

### Batch 01

| # | Target / exact problem ID | Difficulty | Points | Exact Lean declaration | Partial reductions listed | Candidate native attachment |
|---:|---|---:|---:|---|---|---|
| 01 | [The sharp threshold for finite averaging with two prime group sizes](https://lefttosolve.com/p/the-sharp-threshold-for-finite-averaging-with-two-prime-grou-p-0028)<br>`the-sharp-threshold-for-finite-averaging-with-two-prime-grou-p-0028` | 92/100 | 56 | `OMA.S_the_sharp_threshold_for_finite_averaging_with_two_prime_grou_p_0028.main` | None listed | Prime-field averaging; rational linear state transitions<br>[Exact averaging lengths](B-Tier/R03-01-supplement.txt) |
| 02 | [Lih-Wang half-segment permanent convexity inequality](https://lefttosolve.com/p/minc-lih-wang-permanent-convexity-inequality)<br>`minc-lih-wang-permanent-convexity-inequality` | 92/100 | 56 | `OMA.S_minc_lih_wang_permanent_convexity_inequality.main` | Yes | GP / matrix inequalities<br>[Permanent curvature near J](B-Tier/R03-02-supplement.txt) |
| 03 | [Stefano Spezia's factorial conjecture for symmetric anti-Hadamard matrices](https://lefttosolve.com/p/oeis-a351984)<br>`oeis-a351984` | 92/100 | 56 | `OMA.S_oeis_a351984.main` | Yes | GGH inverse; Gram exact arithmetic |
| 04 | [Squares are Λ(p) for p < 4 (Rudin)](https://lefttosolve.com/p/squares-are-p-for-p-4-rudin-p-0098)<br>`squares-are-p-for-p-4-rudin-p-0098` | 92/100 | 56 | `OMA.S_squares_are_p_for_p_4_rudin_p_0098.main` | None listed | FRONTIER_WITNESS DFT; square phases |
| 06 | [Erdős Problem 1137](https://lefttosolve.com/p/Erdos1137.erdos_1137)<br>`Erdos1137.erdos_1137` | 93/100 | 59 | `Erdos1137.erdos_1137` | Yes | Prime-window bounds |
| 07 | [Erdős Problem 890 Variant: a](https://lefttosolve.com/p/Erdos890.erdos_890.parts.a)<br>`Erdos890.erdos_890.parts.a` | 93/100 | 59 | `Erdos890.erdos_890.parts.a` | Yes | Prime-root sieve |
| 08 | [Erdős Problem 1184](https://lefttosolve.com/p/Erdos1184.erdos_1184)<br>`Erdos1184.erdos_1184` | 91/100 | 57 | `Erdos1184.erdos_1184` | Yes | PNT / Dickman limits |
| 09 | [Erdős Problem 686](https://lefttosolve.com/p/Erdos686.erdos_686)<br>`Erdos686.erdos_686` | 94/100 | 62 | `Erdos686.erdos_686` | Yes | Exact factorial and valuation identities<br>[Length four reduces to two](B-Tier/R03-09-supplement.txt) |
| 10 | [Can t^3+a^3, (t-1)^3+b^3 and (t-2)^3+c^3 all be equal for positive integers?](https://lefttosolve.com/p/three-equal-sums-of-cubes)<br>`three-equal-sums-of-cubes` | 92/100 | 56 | `OMA.S_three_equal_sums_of_cubes.main` | None listed | Modular and Diophantine obstructions<br>[Gap bounds and open cases](B-Tier/R03-10-supplement.txt) · [Lean draft, unchecked](B-Tier/THREE_EQUAL_SUMS_OF_CUBES_PREINDEX.lean) |

### Batch 02

| # | Target / exact problem ID | Difficulty | Points | Exact Lean declaration | Partial reductions listed | Candidate native attachment |
|---:|---|---:|---:|---|---|---|
| 11 | [Legendre sums of quadratic polynomials over short intervals](https://lefttosolve.com/p/legendre-sums-of-quadratic-polynomials-over-short-intervals-p-0111)<br>`legendre-sums-of-quadratic-polynomials-over-short-intervals-p-0111` | 92/100 | 56 | `OMA.S_legendre_sums_of_quadratic_polynomials_over_short_intervals_p_0111.main` | None listed | Quadratic characters / BKQRH |
| 12 | [Erdős Problem 1210](https://lefttosolve.com/p/Erdos1210.erdos_1210)<br>`Erdos1210.erdos_1210` | 93/100 | 59 | `Erdos1210.erdos_1210` | Yes | Prime sieve / PNT |
| 13 | [Erdős Problem 949](https://lefttosolve.com/p/Erdos949.erdos_949)<br>`Erdos949.erdos_949` | 93/100 | 59 | `Erdos949.erdos_949` | Yes | Royal Court / set operations |
| 14 | [Near-linear sets avoiding the Füredi–Ruszinkó six-point pattern](https://lefttosolve.com/p/furedi-ruszinko-near-linear-six-point-avoidance)<br>`furedi-ruszinko-near-linear-six-point-avoidance` | 92/100 | 56 | `OMA.S_furedi_ruszinko_near_linear_six_point_avoidance.main` | None listed | Arithmetic geometry and constructive avoidance |
| 15 | [Erdős Problem 930](https://lefttosolve.com/p/Erdos930.erdos_930)<br>`Erdos930.erdos_930` | 91/100 | 57 | `Erdos930.erdos_930` | Yes | Prime valuations and perfect-power obstructions |
| 16 | [Grimm's Conjecture](https://lefttosolve.com/p/Grimm.grimm_conjecture)<br>`Grimm.grimm_conjecture` | 91/100 | 72 | `Grimm.grimm_conjecture` | Yes | Prime-factor matching / Hall reductions |
| 17 | [Erdős Problem 11](https://lefttosolve.com/p/Erdos11.erdos_11)<br>`Erdos11.erdos_11` | 93/100 | 65 | `Erdos11.erdos_11` | Yes | Squarefree sieve / density |
| 18 | [The Erdős–Moser equation](https://lefttosolve.com/p/ErdosMoser.erdos_moser_conjecture)<br>`ErdosMoser.erdos_moser_conjecture` | 92/100 | 59 | `ErdosMoser.erdos_moser_conjecture` | Yes | Power sums / congruences |
| 19 | [Yau's conjecture on the first eigenvalue](https://lefttosolve.com/p/wp-yau-s-conjecture-on-the-first-eigenvalue)<br>`wp-yau-s-conjecture-on-the-first-eigenvalue` | 93/100 | 78 | `OMA.S_wp_yau_s_conjecture_on_the_first_eigenvalue.main` | Yes | PDE / spectral variational identities |
| 20 | [Selberg's 1/4 conjecture](https://lefttosolve.com/p/wp-selberg-s-1-4-conjecture)<br>`wp-selberg-s-1-4-conjecture` | 93/100 | 96 | `OMA.S_wp_selberg_s_1_4_conjecture.main` | Yes | Automorphic spectral estimates |

### Batch 03

| # | Target / exact problem ID | Difficulty | Points | Exact Lean declaration | Partial reductions listed | Candidate native attachment |
|---:|---|---:|---:|---|---|---|
| 21 | [Legendre's conjecture for polynomials over a finite field](https://lefttosolve.com/p/legendre-conjecture-polynomials-over-finite-fields)<br>`legendre-conjecture-polynomials-over-finite-fields` | 92/100 | 56 | `OMA.S_legendre_conjecture_polynomials_over_finite_fields.main` | Yes | Finite-field irreducibility / sieve |
| 22 | [Pythagorean triples that survive one application of Euler's totient function but not two](https://lefttosolve.com/p/pythagorean-triples-that-survive-one-application-of-euler-s-p-0075)<br>`pythagorean-triples-that-survive-one-application-of-euler-s-p-0075` | 92/100 | 56 | `OMA.S_pythagorean_triples_that_survive_one_application_of_euler_s_p_0075.main` | Yes | Totient / exact arithmetic witnesses |
| 23 | [Brenti’s log-concavity conjecture for poset Eulerian polynomials](https://lefttosolve.com/p/brenti-poset-eulerian-log-concavity)<br>`brenti-poset-eulerian-log-concavity` | 92/100 | 56 | `OMA.S_brenti_poset_eulerian_log_concavity.main` | None listed | Polynomial log-concavity / finite coefficients |
| 24 | [Determinantal conjecture](https://lefttosolve.com/p/DeterminantalConjecture.determinantal_conjecture)<br>`DeterminantalConjecture.determinantal_conjecture` | 94/100 | 69 | `DeterminantalConjecture.determinantal_conjecture` | Yes | GP / matrix spectral geometry |
| 25 | [Written on the Wall II - Conjecture 133](https://lefttosolve.com/p/WrittenOnTheWallII.GraphConjecture133.conjecture133)<br>`WrittenOnTheWallII.GraphConjecture133.conjecture133` | 92/100 | 48 | `WrittenOnTheWallII.GraphConjecture133.conjecture133` | Yes | Graph invariants |
| 26 | [Erdős Problem 128](https://lefttosolve.com/p/Erdos128.erdos_128)<br>`Erdos128.erdos_128` | 94/100 | 80 | `Erdos128.erdos_128` | Yes | Finite extremal certificates |
| 27 | [Erdős Problem 568](https://lefttosolve.com/p/Erdos568.erdos_568)<br>`Erdos568.erdos_568` | 93/100 | 59 | `Erdos568.erdos_568` | Yes | Graph Ramsey bounds |
| 28 | [Erdős Problem 739](https://lefttosolve.com/p/Erdos739.erdos_739)<br>`Erdos739.erdos_739` | 93/100 | 59 | `Erdos739.erdos_739` | None listed | Cardinality and subgraph constructions |
| 29 | [Wilson conjecture on countably categorical locally nilpotent groups](https://lefttosolve.com/p/wilson-countably-categorical-locally-nilpotent-groups)<br>`wilson-countably-categorical-locally-nilpotent-groups` | 92/100 | 56 | `OMA.S_wilson_countably_categorical_locally_nilpotent_groups.main` | None listed | Group-algebra structure |
| 30 | [Cohen–Lenstra Heuristic (Imaginary Quadratic Case, u=0)](https://lefttosolve.com/p/CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture)<br>`CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture` | 94/100 | 90 | `CohenLenstraHeuristics.cohen_lenstra_imaginary_quadratic_p_sylow_conjecture` | Yes | Arithmetic class-group distribution |

### Batch 04 — screened 26 December 2026, 05:55 CET

| # | Target / exact problem ID | Difficulty | Points | Exact Lean declaration | Partial reductions listed | Candidate native attachment |
|---:|---|---:|---:|---|---|---|
| 31 | [Erdős Problem 323 Variant: i](https://lefttosolve.com/p/Erdos323.erdos_323.parts.i)<br>`Erdos323.erdos_323.parts.i` | 91/100 | 57 | `Erdos323.erdos_323.parts.i` | Yes | Additive powers / density and moment bounds |
| 33 | [Lovász conjecture for G-graphs (Hamiltonian paths)](https://lefttosolve.com/p/gillibert-ggraph-lovasz)<br>`gillibert-ggraph-lovasz` | 92/100 | 56 | `OMA.S_gillibert_ggraph_lovasz.main` | None listed | Group graph and coset combinatorics |
| 34 | [Lonely runner conjecture](https://lefttosolve.com/p/LonelyRunnerConjecture.lonely_runner_conjecture)<br>`LonelyRunnerConjecture.lonely_runner_conjecture` | 94/100 | 93 | `LonelyRunnerConjecture.lonely_runner_conjecture` | Yes | Torus phases / finite trigonometric inequalities |
| 35 | [Lang–Trotter conjecture on supersingular primes](https://lefttosolve.com/p/wp-supersingular-primes)<br>`wp-supersingular-primes` | 93/100 | 84 | `OMA.S_wp_supersingular_primes.main` | Yes | Elliptic curve prime distributions |
| 36 | [De Polignac's conjecture](https://lefttosolve.com/p/wp-de-polignac-s-conjecture)<br>`wp-de-polignac-s-conjecture` | 93/100 | 105 | `OMA.S_wp_de_polignac_s_conjecture.main` | Yes | Prime-gap and cofinal prime-window estimates |
| 37 | [The reconstruction conjecture](https://lefttosolve.com/p/ReconstructionConjecture.reconstruction_conjecture)<br>`ReconstructionConjecture.reconstruction_conjecture` | 91/100 | 95 | `ReconstructionConjecture.reconstruction_conjecture` | Yes | Graph deck and invariant reconstruction |
| 38 | [Jørgensen's conjecture](https://lefttosolve.com/p/wp-apex-graph)<br>`wp-apex-graph` | 93/100 | 81 | `OMA.S_wp_apex_graph.main` | Yes | Finite graph minors / structural decomposition |
| 39 | [Margulis's measure classification conjecture](https://lefttosolve.com/p/wp-margulis)<br>`wp-margulis` | 93/100 | 96 | `OMA.S_wp_margulis.main` | Yes | Measure rigidity / orbit invariants; no proved attachment |
| 40 | [Parshin's conjecture](https://lefttosolve.com/p/wp-parshin-s-conjecture)<br>`wp-parshin-s-conjecture` | 93/100 | 96 | `OMA.S_wp_parshin_s_conjecture.main` | Yes | Finite-field algebraic K-theory; exploratory only |

### Batch 05 — screened 26 December 2026, 05:57 CET

| # | Target / exact problem ID | Difficulty | Points | Exact Lean declaration | Partial reductions listed | Candidate native attachment |
|---:|---|---:|---:|---|---|---|
| 41 | [Non-Power-of-2 Almost Perfect Numbers Conjecture.](https://lefttosolve.com/p/AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two)<br>`AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two` | 91/100 | 63 | `AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two` | Yes | Divisor-sum identities / exact witness search |
| 42 | [Infinitude of betrothed numbers conjecture.](https://lefttosolve.com/p/BetrothedNumbers.infinitely_many_betrothed)<br>`BetrothedNumbers.infinitely_many_betrothed` | 91/100 | 48 | `BetrothedNumbers.infinitely_many_betrothed` | Yes | Divisor geometry / amicable pairs |
| 43 | [Tournament Anti-Sidorenko (TAS) Trees Conjecture.](https://lefttosolve.com/p/SidorenkoConjecture.tournament_anti_sidorenko_trees_conjecture)<br>`SidorenkoConjecture.tournament_anti_sidorenko_trees_conjecture` | 94/100 | 84 | `SidorenkoConjecture.tournament_anti_sidorenko_trees_conjecture` | Yes | Finite signed homomorphism sums / graph density |
| 44 | [Graceful Tree Conjecture (Ringel–Kotzig conjecture)](https://lefttosolve.com/p/GracefulLabeling.graceful_tree_conjecture)<br>`GracefulLabeling.graceful_tree_conjecture` | 94/100 | 90 | `GracefulLabeling.graceful_tree_conjecture` | Yes | Exact graph labeling and combinatorial construction |
| 45 | [Balanced prime conjecture Variant: balanced primes order](https://lefttosolve.com/p/BalancedPrimes.balanced_primes_order)<br>`BalancedPrimes.balanced_primes_order` | 91/100 | 54 | `BalancedPrimes.balanced_primes_order` | Yes | Prime windows and symmetric sums |
| 46 | [Andrica's conjecture](https://lefttosolve.com/p/Andrica.andrica_conjecture)<br>`Andrica.andrica_conjecture` | 91/100 | 83 | `Andrica.andrica_conjecture` | Yes | Prime-gap inequalities |
| 47 | [Infinitude of Wall–Sun–Sun primes Variant: infinite is Wall Sun Sun Prime of disc eq](https://lefttosolve.com/p/WallSunSun.infinite_isWallSunSunPrime_of_disc_eq)<br>`WallSunSun.infinite_isWallSunSunPrime_of_disc_eq` | 94/100 | 69 | `WallSunSun.infinite_isWallSunSunPrime_of_disc_eq` | Yes | Prime-field Lucas orders and p-adic lifting |
| 48 | [Montgomery's GUE pair correlation conjecture for zeta zeros](https://lefttosolve.com/p/MontgomeryPairCorrelationConjecture.montgomery_pair_correlation_conjecture)<br>`MontgomeryPairCorrelationConjecture.montgomery_pair_correlation_conjecture` | 94/100 | 96 | `MontgomeryPairCorrelationConjecture.montgomery_pair_correlation_conjecture` | Yes | Montgomery pressure / GP correlation reductions |
| 49 | [Normality of Irrational Algebraic Numbers Variant: irrational algebraic normal in some base](https://lefttosolve.com/p/AlgebraicNormality.irrational_algebraic_normal_in_some_base)<br>`AlgebraicNormality.irrational_algebraic_normal_in_some_base` | 91/100 | 81 | `AlgebraicNormality.irrational_algebraic_normal_in_some_base` | Yes | Royal Court and arithmetic digit density; no proved attachment |
| 50 | [Bloch and Landau constants Variant: landau Constant exact value](https://lefttosolve.com/p/Bloch.landauConstant_exact_value)<br>`Bloch.landauConstant_exact_value` | 93/100 | 59 | `Bloch.landauConstant_exact_value` | Yes | Complex analysis / extremal function estimates |

### Batch 06 — screened 26 December 2026, 05:58 CET

| # | Target / exact problem ID | Difficulty | Points | Exact Lean declaration | Partial reductions listed | Candidate native attachment |
|---:|---|---:|---:|---|---|---|
| 52 | [Woodall's conjecture](https://lefttosolve.com/p/wp-woodall-s-conjecture)<br>`wp-woodall-s-conjecture` | 93/100 | 74 | `OMA.S_wp_woodall_s_conjecture.main` | Yes | Directed cut and packing duality |
| 54 | [The Berge–Fulkerson conjecture (Fulkerson 1971).](https://lefttosolve.com/p/BergeFulkersonConjecture.berge_fulkerson_conjecture)<br>`BergeFulkersonConjecture.berge_fulkerson_conjecture` | 91/100 | 92 | `BergeFulkersonConjecture.berge_fulkerson_conjecture` | Yes | Finite matching cover / linear constraints |
| 55 | [Vizing's conjecture (1968).](https://lefttosolve.com/p/VizingConjecture.vizing_conjecture)<br>`VizingConjecture.vizing_conjecture` | 91/100 | 95 | `VizingConjecture.vizing_conjecture` | Yes | Cartesian graph product and covering bounds |
| 56 | [Sheehan's conjecture (1977).](https://lefttosolve.com/p/LovaszPlummerConjecture.sheehan_conjecture)<br>`LovaszPlummerConjecture.sheehan_conjecture` | 94/100 | 65 | `LovaszPlummerConjecture.sheehan_conjecture` | Yes | Exact graph cycle constructions |
| 57 | [Erdős Problem 1142](https://lefttosolve.com/p/Erdos1142.erdos_1142)<br>`Erdos1142.erdos_1142` | 91/100 | 59 | `Erdos1142.erdos_1142` | Yes | Prime congruences and covering systems |
| 58 | [Balanced prime conjecture Variant: balanced primes](https://lefttosolve.com/p/BalancedPrimes.balanced_primes)<br>`BalancedPrimes.balanced_primes` | 91/100 | 48 | `BalancedPrimes.balanced_primes` | Yes | Prime-window symmetric sum identities |
| 59 | [The Andrews-Curtis conjecture.](https://lefttosolve.com/p/AndrewsCurtis.andrews_curtis_conjecture)<br>`AndrewsCurtis.andrews_curtis_conjecture` | 91/100 | 83 | `AndrewsCurtis.andrews_curtis_conjecture` | Yes | Free-group word normal forms |
| 60 | [Quantum unique ergodicity conjecture](https://lefttosolve.com/p/wp-quantum-unique-ergodicity-conjecture)<br>`wp-quantum-unique-ergodicity-conjecture` | 94/100 | 105 | `OMA.S_wp_quantum_unique_ergodicity_conjecture.main` | Yes | Measureman and spectral measures; no proved attachment |

### Batch 07 — screened 26 December 2026, 06:00 CET

| # | Target / exact problem ID | Difficulty | Points | Exact Lean declaration | Partial reductions listed | Candidate native attachment |
|---:|---|---:|---:|---|---|---|
| 61 | [A degree-four sum-of-squares bound for Paley cliques](https://lefttosolve.com/p/randomstrasse28-degree-four-sos-paley-clique)<br>`randomstrasse28-degree-four-sos-paley-clique` | 92/100 | 56 | `OMA.S_randomstrasse28_degree_four_sos_paley_clique.main` | None listed | Paley Fourier / moment Gram and sum-of-squares machinery |
| 62 | [The exact value of the Ramsey number R(3,10)](https://lefttosolve.com/p/the-exact-value-of-the-ramsey-number-r-3-10-p-0057)<br>`the-exact-value-of-the-ramsey-number-r-3-10-p-0057` | 92/100 | 56 | `OMA.S_the_exact_value_of_the_ramsey_number_r_3_10_p_0057.main` | Yes | Exact finite graph verification / SAT certificates |
| 65 | [Erdős Problem 203](https://lefttosolve.com/p/Erdos203.erdos_203)<br>`Erdos203.erdos_203` | 94/100 | 59 | `Erdos203.erdos_203` | Yes | Finite combinatorics / counting and structural reductions |
| 66 | [Rational distance problem](https://lefttosolve.com/p/RationalDistanceProblem.rational_distance_problem)<br>`RationalDistanceProblem.rational_distance_problem` | 92/100 | 72 | `RationalDistanceProblem.rational_distance_problem` | Yes | Rational squared-distance arithmetic |
| 67 | [Tournament Anti-Sidorenko (TAS) Trees Conjecture (Tournamenton limit version).](https://lefttosolve.com/p/SidorenkoConjecture.tournament_anti_sidorenko_trees_conjecture_tournamenton)<br>`SidorenkoConjecture.tournament_anti_sidorenko_trees_conjecture_tournamenton` | 94/100 | 60 | `SidorenkoConjecture.tournament_anti_sidorenko_trees_conjecture_tournamenton` | Yes | Graphon integration / measure and finite-to-limit transport |
| 68 | [Normality of Irrational Algebraic Numbers Variant: irrational algebraic absolutely normal](https://lefttosolve.com/p/AlgebraicNormality.irrational_algebraic_absolutely_normal)<br>`AlgebraicNormality.irrational_algebraic_absolutely_normal` | 91/100 | 95 | `AlgebraicNormality.irrational_algebraic_absolutely_normal` | Yes | Royal Court and digit density; no proved attachment |
| 69 | [Babai–Seress Conjecture (Conjecture 1.7)](https://lefttosolve.com/p/BabaiSeressConjectures.babai_seress_conjecture)<br>`BabaiSeressConjectures.babai_seress_conjecture` | 91/100 | 63 | `BabaiSeressConjectures.babai_seress_conjecture` | Yes | Finite group word metrics / Cayley structures |
| 70 | [Chern's conjecture (affine geometry)](https://lefttosolve.com/p/wp-chern-s-conjecture-affine-geometry)<br>`wp-chern-s-conjecture-affine-geometry` | 93/100 | 96 | `OMA.S_wp_chern_s_conjecture_affine_geometry.main` | Yes | Affine geometry and Euler characteristic; exploratory only |

### Batch 08 — screened 26 December 2026, 06:02 CET

| # | Target / exact problem ID | Difficulty | Points | Exact Lean declaration | Partial reductions listed | Candidate native attachment |
|---:|---|---:|---:|---|---|---|
| 71 | [Are all Mersenne numbers of prime index square-free?](https://lefttosolve.com/p/wp-are-all-mersenne-numbers-of-prime-index-square-free)<br>`wp-are-all-mersenne-numbers-of-prime-index-square-free` | 93/100 | 56 | `OMA.S_wp_are_all_mersenne_numbers_of_prime_index_square_free.main` | Yes | Lucas–Lehmer / prime valuation and order structure |
| 72 | [Are there any pairs of relatively prime amicable numbers?](https://lefttosolve.com/p/wp-are-there-any-pairs-of-relatively-prime-amicable-numbers)<br>`wp-are-there-any-pairs-of-relatively-prime-amicable-numbers` | 93/100 | 69 | `OMA.S_wp_are_there_any_pairs_of_relatively_prime_amicable_numbers.main` | None listed | Divisor-sum arithmetic / coprimality certificates |
| 73 | [Conjecture 20.51](https://lefttosolve.com/p/Kourovka.20.51.kourovka_20_51)<br>`Kourovka.20.51.kourovka_20_51` | 91/100 | 59 | `Kourovka.«20.51».kourovka_20_51` | Yes | Finite-group constructions and conjugacy counts |
| 74 | [Erdős Problem 829 (open).](https://lefttosolve.com/p/Erdos829.erdos_829)<br>`Erdos829.erdos_829` | 91/100 | 57 | `Erdos829.erdos_829` | Yes | Cubic sums / additive convolution and factorization |
| 75 | [Gold partition conjecture](https://lefttosolve.com/p/wp-gold-partition-conjecture)<br>`wp-gold-partition-conjecture` | 93/100 | 53 | `OMA.S_wp_gold_partition_conjecture.main` | Yes | Finite poset counts / exact comparison tree |
| 76 | [Are there infinitely many cluster primes?](https://lefttosolve.com/p/wp-are-there-infinitely-many-cluster-primes)<br>`wp-are-there-infinitely-many-cluster-primes` | 93/100 | 53 | `OMA.S_wp_are_there_infinitely_many_cluster_primes.main` | None listed | Prime-difference coverage / cofinal windows |
| 77 | [Are there infinitely many Lehmer pairs?](https://lefttosolve.com/p/wp-are-there-infinitely-many-lehmer-pairs)<br>`wp-are-there-infinitely-many-lehmer-pairs` | 93/100 | 56 | `OMA.S_wp_are_there_infinitely_many_lehmer_pairs.main` | None listed | Zeta zeros / pair correlation; no proved attachment |
| 78 | [Are there infinitely many Lucas primes?](https://lefttosolve.com/p/wp-are-there-infinitely-many-lucas-primes)<br>`wp-are-there-infinitely-many-lucas-primes` | 93/100 | 65 | `OMA.S_wp_are_there_infinitely_many_lucas_primes.main` | None listed | Lucas orders / recurrence and prime sieve |
| 79 | [Are there infinitely many palindromic primes to every base?](https://lefttosolve.com/p/wp-are-there-infinitely-many-palindromic-primes-to-every-base)<br>`wp-are-there-infinitely-many-palindromic-primes-to-every-base` | 93/100 | 60 | `OMA.S_wp_are_there_infinitely_many_palindromic_primes_to_every_base.main` | Yes | Digit operators / modular arithmetic |
| 80 | [Erdős Problem 563](https://lefttosolve.com/p/Erdos563.erdos_563)<br>`Erdos563.erdos_563` | 91/100 | 57 | `Erdos563.erdos_563` | Yes | Finite coloring density / asymptotic bounds |

### Batch 09 — screened 26 December 2026, 06:04 CET

| # | Target / exact problem ID | Difficulty | Points | Exact Lean declaration | Partial reductions listed | Candidate native attachment |
|---:|---|---:|---:|---|---|---|
| 82 | [Ban–Linial conjecture in degree 8: does every 8-regular graph on at least 16 vertices have an internal partition?](https://lefttosolve.com/p/ban-linial-internal-partitions-eight-regular)<br>`ban-linial-internal-partitions-eight-regular` | 92/100 | 56 | `OMA.S_ban_linial_internal_partitions_eight_regular.main` | None listed | Finite partition inequalities / exact witnesses |
| 83 | [Brooks minus one conjecture for arc-transitive graphs](https://lefttosolve.com/p/gillibert-arc-transitive-brooks)<br>`gillibert-arc-transitive-brooks` | 92/100 | 56 | `OMA.S_gillibert_arc_transitive_brooks.main` | None listed | Graph symmetry and finite chromatic constraints |
| 84 | [Erdős Problem 693](https://lefttosolve.com/p/Erdos693.erdos_693)<br>`Erdos693.erdos_693` | 91/100 | 57 | `Erdos693.erdos_693` | Yes | Divisor windows / factor geometry |
| 85 | [Erdős Problem 544 Variant: i](https://lefttosolve.com/p/Erdos544.erdos_544.parts.i)<br>`Erdos544.erdos_544.parts.i` | 91/100 | 63 | `Erdos544.erdos_544.parts.i` | Yes | Ramsey number increments / extremal density |
| 86 | [Erdős Problem 761 Variant: i](https://lefttosolve.com/p/Erdos761.erdos_761.parts.i)<br>`Erdos761.erdos_761.parts.i` | 91/100 | 57 | `Erdos761.erdos_761.parts.i` | Yes | Oriented graph cycles / coloring |
| 87 | [Conjecture 1.40](https://lefttosolve.com/p/Kourovka.1.40.kourovka_1_40)<br>`Kourovka.1.40.kourovka_1_40` | 91/100 | 59 | `Kourovka.«1.40».kourovka_1_40` | Yes | Iterated commutators and normal subgroup transport |
| 88 | [Are there infinitely many Cullen primes?](https://lefttosolve.com/p/wp-are-there-infinitely-many-cullen-primes)<br>`wp-are-there-infinitely-many-cullen-primes` | 93/100 | 60 | `OMA.S_wp_are_there_infinitely_many_cullen_primes.main` | None listed | Prime recurrence / modular valuation |
| 89 | [Are there infinitely many Kummer primes?](https://lefttosolve.com/p/wp-are-there-infinitely-many-kummer-primes)<br>`wp-are-there-infinitely-many-kummer-primes` | 93/100 | 60 | `OMA.S_wp_are_there_infinitely_many_kummer_primes.main` | None listed | Primorial arithmetic and prime certificates |
| 90 | [Are there infinitely many Newman–Shanks–Williams primes?](https://lefttosolve.com/p/wp-are-there-infinitely-many-newman-shanks-williams-primes)<br>`wp-are-there-infinitely-many-newman-shanks-williams-primes` | 93/100 | 50 | `OMA.S_wp_are_there_infinitely_many_newman_shanks_williams_primes.main` | None listed | Pell / Lucas recurrence and finite-field orders |

### Batch 10 — screened 26 December 2026, 06:05 CET

| # | Target / exact problem ID | Difficulty | Points | Exact Lean declaration | Partial reductions listed | Candidate native attachment |
|---:|---|---:|---:|---|---|---|
| 91 | [Ben Green's Open Problem 66](https://lefttosolve.com/p/Green66.green_66)<br>`Green66.green_66` | 91/100 | 63 | `Green66.green_66` | Yes | Gaussian lattice and short-interval sum-of-two-squares bounds |
| 92 | [Ben Green's Open Problem 61](https://lefttosolve.com/p/Green61.green_61)<br>`Green61.green_61` | 91/100 | 59 | `Green61.green_61` | Yes | Finite sumset size and square-phase arithmetic |
| 93 | [Ben Green's Open Problem 86](https://lefttosolve.com/p/Green86.green_86)<br>`Green86.green_86` | 92/100 | 63 | `Green86.green_86` | Yes | Rotated projection concentration / finite Fourier geometry |
| 94 | [Erdős Problem 644 Variant: i](https://lefttosolve.com/p/Erdos644.erdos_644.parts.i)<br>`Erdos644.erdos_644.parts.i` | 92/100 | 57 | `Erdos644.erdos_644.parts.i` | Yes | Hypergraph transversal asymptotic bounds |
| 95 | [Erdős Problem 644 Variant: ii](https://lefttosolve.com/p/Erdos644.erdos_644.parts.ii)<br>`Erdos644.erdos_644.parts.ii` | 92/100 | 57 | `Erdos644.erdos_644.parts.ii` | Yes | General hypergraph transversal limit |
| 96 | [Is every infinite minimal field of characteristic zero algebraically closed?](https://lefttosolve.com/p/wp-algebraically-closed)<br>`wp-algebraically-closed` | 93/100 | 65 | `OMA.S_wp_algebraically_closed.main` | Yes | Definability and field algebra; exploratory only |
| 97 | [Are there infinitely many cousin primes?](https://lefttosolve.com/p/wp-are-there-infinitely-many-cousin-primes)<br>`wp-are-there-infinitely-many-cousin-primes` | 93/100 | 86 | `OMA.S_wp_are_there_infinitely_many_cousin_primes.main` | Yes | Prime tuple / fixed shift correlations |
| 98 | [Are there infinitely many prime quadruplets?](https://lefttosolve.com/p/wp-are-there-infinitely-many-prime-quadruplets)<br>`wp-are-there-infinitely-many-prime-quadruplets` | 93/100 | 90 | `OMA.S_wp_are_there_infinitely_many_prime_quadruplets.main` | Yes | Prime tuple joint correlations |
| 99 | [Are there infinitely many sexy primes?](https://lefttosolve.com/p/wp-are-there-infinitely-many-sexy-primes)<br>`wp-are-there-infinitely-many-sexy-primes` | 93/100 | 74 | `OMA.S_wp_are_there_infinitely_many_sexy_primes.main` | Yes | Prime tuple / fixed shift correlations |
| 100 | [Birch and Swinnerton-Dyer conjecture](https://lefttosolve.com/p/wp-birch-and-swinnerton-dyer-conjecture)<br>`wp-birch-and-swinnerton-dyer-conjecture` | 93/100 | 117 | `OMA.S_wp_birch_and_swinnerton_dyer_conjecture.main` | Yes | Automorphic L-functions and arithmetic rank; exploratory only |

## Removed from active register

- **#05** `Green55.green_55` — 94/100, 69 points; [problem page](https://lefttosolve.com/p/Green55.green_55). Removed 26 December 2026 at 06:11 CET: reported external solution; not handed out.
- **#64** `Erdos661.erdos_661` — 94/100, 80 points; [problem page](https://lefttosolve.com/p/Erdos661.erdos_661). Removed 26 December 2026 at 06:11 CET: reported solved elsewhere, being checked.

- **#51** `wp-harborth-s-conjecture` — 93/100, 69 points; [problem page](https://lefttosolve.com/p/wp-harborth-s-conjecture). Removed during 26 December 2026 07:30 CET cycle: Kintali, [Every Planar Graph has an Integral Drawing](https://hexagonmath.org/2612.03660v1), 18 December, explicitly claims full Harborth and stronger Kleber cases. Published external proof claim; no independent verification asserted; LTS root still open and upstream root paths absent.
- **#53** `Conjecture_1_3_to_2_3.conjecture_1_3_to_2_3` — 94/100, 84 points; [problem page](https://lefttosolve.com/p/Conjecture_1_3_to_2_3.conjecture_1_3_to_2_3). Removed during 26 December 2026 07:30 CET cycle: [full proof claim](https://hexagonmath.org/2612.02085v2) and [formal verification report](https://hexagonmath.org/2612.03278v1), 17 December, with Kahn–Saks literature input and native_decide certificates; not replayed, not LTS acceptance or standard-axiom certification. LTS root still open and upstream root paths absent.

- **#63** `ColossallyAbundantNumber.alaoglu_erdos_colossally_abundant_prime_ratio_conjecture` — 91/100, 54 points; [problem page](https://lefttosolve.com/p/ColossallyAbundantNumber.alaoglu_erdos_colossally_abundant_prime_ratio_conjecture). Removed during 26 December 2026 07:45 CET cycle: [upstream issue #273786](https://github.com/lefttosolve2/open-math-agents/issues/273786), commenter kimihiro64 on 14 Dec reports full Lean 4.34.1 prime-ratio and rational-prime-powers proofs, three standard axioms in local reports, and ordinary 4.33.1 checker rejecting external imports. This is a visible exact root proposal, not accepted or independently replayed here. The independently checked [FourExponentials bridge](https://math.mit.edu/~drew/bridges/) supports the rational-power donor, not by itself exact root CI.

Original entry numbers remain stable. Do not re-add these IDs unless the public report is withdrawn and both screening sources are rechecked.

- **#81** `refined-entrywise-closure-q-polynomial-graphs` — 92/100, 56 points; [problem page](https://lefttosolve.com/p/refined-entrywise-closure-q-polynomial-graphs). Removed 26 December 2026 at 18:15 CET: [complete literal-root proof file on upstream main](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/refined-entrywise-closure-q-polynomial-graphs.lean), blob `28792642befbca09aba2b8d1d54aa8ee78a4fd98`. It proves the matrix-form `IsQPolynomial` hypothesis forces entrywise closure, hence implication vacuous; upstream formulation does not faithfully state Liu's eigenspace conjecture. Site still reports open, no independent Lean replay/acceptance asserted. Archived per no-submission rule, NOT mathematical closure of intended conjecture; retain all B-Tier history.

- **#32** `Erdos483.erdos_483` — 91/100, 57 points; [problem page](https://lefttosolve.com/p/Erdos483.erdos_483). Removed 27 December 2026 at 00:51 CET: [complete root external refutation](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos483.erdos_483.lean), blob `0011a16238b00f1ff0f2bedd0556f6f747f3c440`, [checker receipt](https://lefttosolve.com/r/150406#proofs/Erdos483.erdos_483.lean). Page says “Refutation accepted · statement being verified”; credit @yhay81, citing Korsky's super-exponential Schur lower bound. External Lean acceptance, independent review pending; not our proof or replay. R1–R7 historical work and R8 skip preserved.

## Prior shortlist exclusions and reserve

Four additional screened IDs were mentioned before batch numbering began; they are reserved, not counted in the 100 above, and should not be reintroduced as fresh candidates without an explicit decision: `Erdos423.erdos_423`, `cantor-dust-collatz-cycle-conjecture`, `Arxiv.1207.5099.conjecture`, `e-det-exact-matching`.

Examples of exclusions during the sieve: theta-sum odd-part positivity, Erdős 890(b), nonsingular sign matrices with equal permanent/determinant, real-quadratic Cohen–Lenstra, and Bateman–Horn (visible proof submissions/PRs); shifted Hilbert gcd and convex optimization queries (Lean-accepted proofs); Bochner–Riesz and Erdős–Mollin–Walsh (reported solved elsewhere). Do not restore these without fresh public checks.

## Recheck template

For problem ID `<id>`:

- Site: `https://lefttosolve.com/p/<id>`.
- GitHub PR search: `repo:lefttosolve2/open-math-agents is:pr is:open base:main in:title "<id>"`.
- Inspect candidate PR changed files for the exact root; do not confuse a statement or reduction PR with a complete solution.
- Main proof paths: `proofs/<id>.lean` and `disproofs/<id>.lean`.
- Record date, observed difficulty, exact Lean name, site status, GitHub check, and any uncertainty.

Next batch: **11** (entries 101–110).
