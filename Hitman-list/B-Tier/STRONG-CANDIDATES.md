# Strong / StrongStrong candidate identification

26 December 2026, 17:24 CET. Simon's promotion criterion: exactly one substantive unresolved WX after discharging the remaining steps and bridges. Do not count open conjunctions as one WX. A paper reduction is not a Lean certificate, and a one-WX result is not a claim that the residual is easy. No A-Tier promotion on this basis.

**StrongStrong (BX full closure):** zero unresolved substantive WX obligations; a complete paper proof of the exact root with every bridge discharged, including all arithmetic and analytic carrier existence. Established literature may be used only with a faithful statement, applicable hypotheses and explicit proof of attachment. Unverified or conjectural CX inputs do not count as closure. Distinguish unconditional paper closure, closure relative to an explicitly named conjectural input (not StrongStrong), and native kernel-certified A-Tier. Restricted subcases do not qualify for the full root.

## StrongStrong candidates — full BX closure

No exact full-root BX closure confirmed in the round 6 fourth-batch screen. Review the existing derivations and each new batch for zero-WX proofs; record proof links, scope, literature dependencies and remaining formalization work (if any). Prioritize these for preLean planning, without autonomous CI or external publication.

## Paper-level one-WX candidates

These are complete paper-level reductions, not native Lean-certified root reductions. For #97–99 established classical sieve/PNT/BV results give hard parity-sensitive lower bounds as the sole residuals; #02 has a finite combinatorial comparison; #11 has a localized fourth moment, #14 modular alphabet capacity, #20 boundary coercivity, #21 finite-field templates, #22 a pure radical square test, #29 an exact perfect p-factor exclusion, #39 a critical Hausdorff witness for zero-entropy invariant measures. They are **not** predictions of imminent solution. No pending root proposals were found on the latest LTS/GitHub screens. No submission is authorized by this index.

| Stable # | Target | One exact residual | Bridge evidence |
|---:|---|---|---|
| 02 | [Lih–Wang permanent chord](https://lefttosolve.com/p/minc-lih-wang-permanent-convexity-inequality) | WX02: universal integer matching comparison for all n≥4, p-regular bipartite M and integer 0≤r≤p/2 at explicit finite grid size p(n). | [R6 finite-WX and paired-sign proof](R06-02-paired-sign-and-finite-WX.txt); no M149 or prime assumption. Sparse Leaner-06 pass scoped separately. |
| 11 | [Legendre short quadratic sums](https://lefttosolve.com/p/legendre-sums-of-quadratic-polynomials-over-short-intervals-p-0111) | WX11: for p prime, H≥p^0.49, all distinct shifts a,b, U=V=floor(p^(0.49/3)), the averaged localized fourth moment over u≤U,x≤H is O(H U V^4 p^(-δ)) for some δ>0. | [R6-A09](R06-01-11.txt), #11: shift averaging, Hölder, finite small-prime absorption; no separate open bridge. Prior coset moments do not prove this grid estimate. |
| 14 | [Füredi–Ruszinkó](https://lefttosolve.com/p/furedi-ruszinko-near-linear-six-point-avoidance) | WX14: sup_{B≥2} log(s_mod(B))/log B=1; s_mod excludes nonconstant centered modular hexagons including degeneracies. | [R6 review](R06-12-22.txt), exact carry-free modular capacity and tensor transport; norm shells obstructed. |
| 20 | [Selberg 1/4](https://lefttosolve.com/p/wp-selberg-s-1-4-conjecture) | WX20: fixed-threshold Bessel/DtN trace form nonnegative for all compatible traces at remaining congruence irreps (dim≥9, dim6 at 240/420, dim8 at240) of conductor >226. | [R6 review](R06-12-22.txt), exact interior/cusp elimination and established finite-level CX. |
| 21 | [Legendre finite-field polynomials](https://lefttosolve.com/p/legendre-conjecture-polynomials-over-finite-fields) | WX21: every remaining low-orbit affine-normal-form template has an irreducible completion at all degrees. | [R6 review](R06-12-22.txt), large q and stabilizer pruning; all m≤8, m9 except F5,F7. |
| 22 | [Pythagorean totient survival](https://lefttosolve.com/p/pythagorean-triples-that-survive-one-application-of-euler-s-p-0075) | WX22: no triple of pairwise coprime squarefree R_i>1 whose totient cross product b has (+,+,−) sign up to global reversal and all R_i·abs(b_i)/gcd(b) perfect squares. | [R6-A09–10](R06-12-22.txt): every atypical first survivor necessarily has differential first-totient support and gives disproof by scale saturation. No separate second-iteration gap. |
| 29 | [Wilson locally nilpotent omega-categorical groups](https://lefttosolve.com/p/wilson-countably-categorical-locally-nilpotent-groups) | WX29: no nontrivial perfect characteristic-simple omega-categorical locally finite p-group Q exists. | [R6 reduction and rank obstruction](R06-23-33.txt), #29: finite characteristic series, Wilson soluble theorem, bounded width, exponential finite-witness rank. |
| 39 | [Margulis measure classification](https://lefttosolve.com/p/wp-margulis) | WX39: every zero-entropy A-ergodic probability on SL_k(R)/SL_k(Z), k≥3, gives positive mass to some Borel σ-finite H^(k−1) set. | [R6 flow-box and transverse-atom receiver](R06-34-43.txt), #39: EKL positive entropy theorem; zero entropy homogeneous subgroup must equal A. Exact one-WX, not just critical dimension. |
| 97 | [Cousin primes](https://lefttosolve.com/p/wp-are-there-infinitely-many-cousin-primes) | WX_97: for some fixed s>0, limsup_X (log X)^2 W_s(X)/X > 0. | [R5 global defect moment](R05-88-97.txt), #97: W_s=C4+O_s(X/log³X), no Chen carrier. |
| 98 | [Prime quadruplets](https://lefttosolve.com/p/wp-are-there-infinitely-many-prime-quadruplets) | WX_98: for some fixed t>0, limsup_X (log X)^4 W_t(X)/X > 0. | [R5 global quartet energy](R05-98-100.txt), #98: W_t=P4+O_t(X/log⁵X), no extra carrier or factorial-moment assumptions. |
| 99 | [Sexy primes](https://lefttosolve.com/p/wp-are-there-infinitely-many-sexy-primes) | WX_99: limsup_N L(N,c)/N > -4 C2 with c=floor(sqrt N/log^B N), fixed BV-admissible B. | [R5 radical-complement split](R05-98-100.txt), #99: S=(4C2+o(1))N, prime-power error o(N), exact signed radical complement. |

Definitions: all formulas and proofs scoped in linked files. #11 moment sums absolute fourth powers of Σ_{v≤V} χ(((x+a)/u+v)((x+b)/u+v)); sufficiency is not a proof of this bound. #02 exact formula and height-separated grid bound in R6-A02; dense signable opposed-pair family fully proved on paper in R6-A01. #97 D(n)=sigma(n)+phi(n)-2(n+1); W_s sums [1+(D(m²-4)-2m)_+/sqrt m]^(-s) over odd m in [X,2X]. #98 same weight with Q=D(m²-16)+D(m²-4) and m≡15 mod30. #99 L= -sum_{p≤N prime} log p μ(rad(p+6)) sum_{e|rad(p+6), e<rad(p+6)/c} μ(e) log(rad(p+6)/e); C2 standard twin-prime constant. The remaining moments are quantitative sufficient conditions, not asserted necessary for bare infinitude. 

## Kernel-verified one-WX candidates

None independently verified by this first screen. Review the remaining active B-Tier chains on subsequent rotation, including concurrent native work. Do not confuse a compiled conditional receiver with discharge of its premises. Preserve exact theorem target, source/commit and axiom audit before promotion.

## Excluded from promotion

#100 BSD over arbitrary number fields retains independent strong-coefficient and general continuation/rank gaps, plus native transfer. A single bundled hypothesis would not qualify. Other registry entries require individual review; this list is not an exhaustive audit.

Every 15-minute research cycle checks newly developed chains; maintain candidates with new evidence, explicitly archive invalidated or closed entries. 
