# A sharp fourth-power criterion for the Riemann hypothesis

This note describes the original sharp modules. See [ANALYTIC.md](ANALYTIC.md) for the mass estimate under RH and [README.md](README.md) for the current targets.

20 December 2026 · main · Lean 4.33.0 · pre-Lean source

For $C(N)=\prod_{p<N}p^{N-p}$, define $F(s)$ to mean that every integer $m\ge s$ satisfies

$$
(m^2+4)^{m^{10}} < m^{2m^{10}} C(m^4)^8.
$$

The intended endpoint is $F(s)\iff \mathrm{RH}\land 6\le s$. In particular, if RH holds, the least starting index is 6. Failure at 5 alone rules out every smaller starting index. This is a proposed equivalence and supplies no independent proof of RH.

**Verification status.** The new Lean modules have had static inspection only. The finite computations passed in JavaScript. No native build of these modules has been submitted. The [earlier E-02 result](https://github.com/randogelist/test/actions/runs/50598367483/job/156127543297) covers the imported implication from `CX_PNT_Q_FOURTH` to ordinary RH at [its own source revision](https://github.com/randogelist/attack-on-stokes/commit/3f3b117a555681b8e9b44b233d70973b107388d0).

## Package and targets

The directory `CX_PNT_Q_FOURTH_CONVERSE` sits alongside `OZDI_asym` and `rh-red` in [attack-on-stokes](https://github.com/randogelist/attack-on-stokes/tree/4c91cfd9d429cb8f27652603a74cd608509c8fa2). The manifest uses sibling paths. The table gives scoped targets, in increasing order of dependency for the sharp part.

| Target | Contents |
|---|---|
| `+CXFourthConverse.main:leanArts` | Original converse with an unspecified constant and the variable-base integer equivalence. |
| `+CXFourthConverse.Sharp.main:leanArts` | Recommended first sharp check. The finite certificate and the two analytic inputs are explicit arguments. |
| `+CXFourthConverse.Sharp.CheckFive:leanArts` | Separate kernel calculation for $C(625)<2^{261110}$ and failure at 5. |
| `+CXFourthConverse.Sharp.CheckPrefix:leanArts` | Separate kernel calculations for the 26 rows. The last rows may be expensive. |
| `+CXFourthConverse.Sharp.Combined:leanArts` | Imports both finite calculations. Its endpoints `rh_iff_prime_product` and `sharp_start` take only `TruncatedPrimitive` and `XiMass`. |

The broad Lake library glob includes all modules. Only the scoped sharp main target avoids importing the two finite computations while checking the sharp criterion. The separate calculations use `decide +kernel`. Their runtime and resource requirements remain untested.

## Directions and remaining inputs

The namespace is `Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp`.

* `rh_of_from` takes $F(s)$ for any $s$. The lower logarithmic inequality gives $\log C(m^4)>m^8/2-m^6$ on the positive part of the tail. This supplies $B_a=1$ for every $1/2<a<1$ in the imported fourth-power theorem.
* `rh_iff_from_32` takes the estimate `RiemannHypothesis → CenteredPsiEnvelope`. No finite computation is used here.
* `rh_iff_six_of_formula` separates that estimate into two analytic hypotheses and takes `PrefixCertificate` for $6\le m<32$. In `classify_starts`, `FiveBound` is needed only to exclude starts below 6.

Write $P(n)=\sum_{k<n}\psi(k)$ and $Z_T$ for the project's conductor-one zeros with $0<\Re\rho<1$ and $|\Im\rho|<T$. The multiplicity $d_\rho$ is `RHRed.Box.mult`. The two statements in `Sharp/Spine/Formula.lean` are formulated independently of RH.

1. **TruncatedPrimitive** asks for a common real $c$ such that, for every integer $n\ge1$ and every $\varepsilon>0$, some $T\ge2$ satisfies
   $$
   \left|P(n)-\left(n^2/2-cn\right)
   +\sum_{\rho\in Z_T}d_\rho\,\Re\frac{n^{1+\rho}}{\rho(1+\rho)}\right|
   \le4+\varepsilon .
   $$
   The paper argument uses $c=\log(2\pi)$ and the integrated explicit formula.
2. **XiMass** asks that for every $T\ge2$,
   $$
   \sum_{\rho\in Z_T}\frac{2d_\rho\Re\rho}{|\rho|^2}\le\frac1{20}.
   $$
   The summands are nonnegative. By the completed xi logarithmic derivative and reflection, their full sum is $2+\gamma-\log(4\pi)<1/20$. The existing bound with an unspecified constant does not give this number.

The draft uses RH to set $\Re\rho=1/2$. Then $|\rho+1|\ge|\rho|$, and each primitive summand is bounded by $n\sqrt n$ times its xi summand. Sending the allowance $\varepsilon$ to zero gives $|P(n)-(n^2/2-cn)|\le n\sqrt n/20+4$. The later layers supply draft derivations under RH through `truncated_of_tent` and `xi_mass_of_rh`. Native verification remains pending.

## Discrete estimate and finite arithmetic

Grouping $k$ between consecutive squares gives

$$
\sum_{k<n^2}\psi(\sqrt k)=(2n-1)P(n)-2\sum_{j<n}P(j).
$$

At $n=m^2$ the linear contribution $-cm^4$ cancels the one in $P(m^4)$. For $m\ge32$ the resulting discrete bound is $m^8/2-\log C(m^4)\le 0.993m^6$. The cubic logarithm estimate requires only $0.993<1-8/(3m^2)$. The [original paper argument](DERIVATION.md) uses integration and obtains $0.992$ instead.

For $6\le m<32$, let $b_p=\lfloor\log_2(p^{128})\rfloor$ at primes and zero elsewhere. At $N=m^4$ put $X=\sum_{p<N}b_p$ and $Y=\sum_{p<N}p b_p$. Each row checks

$$
128000\cdot500m^8\le693147(NX-Y)+128000\cdot917m^6.
$$

The lower bound $\log 2\ge693147/10^6$ then gives a deficit of at most $0.917m^6$. The optional Lean check uses disjoint intervals and a gcd filter against $\min(961,p-1)!$. Every composite $p\le31^4=961^2$ with $p\ge2$ has a proper divisor at most 961. Thus the filter cannot contribute a composite. For $m=5$ the separate bounds are $C(625)<2^{261110}$, $2^{214}25^{1000}<29^{1000}$ and $8\cdot261110\cdot1000<214\cdot 5^{10}$.

[SharpCertificate.js](checks/SharpCertificate.js) computes both moments by a sieve and independently by the gcd filter. All 26 pairs agree. [SharpResult.json](checks/SharpResult.json) records the pairs, integer margins, small-index checks and the rational tail bound. These data are diagnostic. The Lean files import no JavaScript output and declare no additional axioms.
