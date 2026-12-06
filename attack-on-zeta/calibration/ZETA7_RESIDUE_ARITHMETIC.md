# Zeta(7): exact carry windows and residue detection

## Scope

This continues the actual Euler endpoint construction for
`x = oddZeta 3 = Re (riemannZeta 7)` on `main`. The root MMSM project goal
is unchanged. Cofinal nonzero carries remain an open arithmetic obligation.
The statements below give exact tests and finite progress; they do not
assert an AHVRPNT-to-nonvanishing implication.

The integration target is
`+OddZetaConditional.Zeta7CarryArithmetic:leanArts` in `attack-on-zeta`.
Native observations belong to their exact source and request bindings.

## Native result and theorem map

The complete integration target passed on both assigned workers at source
`ea4fe039258c43e48b7b57c83ca1645e03571297`, request publication
`039385b810bbc82bfa087938e128a9439baa7fad`.
Both native builds recorded exit zero and actually built the final
`Zeta7CarryEquivalence` and `Zeta7CarryArithmetic` modules.

- [Worker 07, exact native job](https://github.com/randogelist/test/actions/runs/47649570791/job/146082336232)
- [Worker 08, exact native job](https://github.com/randogelist/test/actions/runs/47649570791/job/146082336238)
- [Complete request-bound observations, including the two repaired cast diagnostics](ZETA7_RESIDUE_NATIVE_WORK_CHECKS.json)

| Module | Accepted endpoint or content |
| --- | --- |
| `Zeta7PrimeCarry` | `predecessor_carry_emod`; conditional prime receiver |
| `Zeta7ResidueWitness` | `ediv_emod_readout`; exact executable residue check |
| `Zeta7CarryWindow` | `eulerCarry_eq_zero_iff_window`; exact width and center |
| `Zeta7CarryBounds` | `eulerCarry_bounds`; strict bounds from the actual enclosure |
| `Zeta7FastEuler` | Equality with factorial-binomial evaluation; exact values at seven and eleven |
| `Zeta7PrimeCut` | `eulerNum_prime_cut_modEq`; actual numerator congruence |
| `Zeta7CarryEquivalence` | `ZETA7_CARRY_IFF`; `ZETA7_WINDOW_ESCAPE_IFF` |
| `Zeta7CarryArithmetic` | `ZETA7_ROUNDED_RESIDUE_IFF`; `diagonal_witness_up_to_ten` |

The sparse factorial-series counterexample in section 5 and the new
prime-square valuation in section 8 remain paper proofs. The native
results establish the listed Lean declarations in their import closure;
they do not establish an inhabitant of a cofinal certificate or any
production admission gate.

## 1. The actual quantities

Write `L_J = A_J / D_J` for the established rational Euler lower endpoint.
The existing enclosure is

\[
0\le x-L_J\le \frac{64}{63\,2^J}.
\]

At the diagonal cutoff define

\[
N_k=2k!A_{k^2}+D_{k^2},\quad Q_k=2D_{k^2},\quad
t_k=\left\lfloor\frac{N_k}{Q_k}\right\rfloor,
\quad \Delta_k=t_{k+1}-(k+1)t_k.
\]

These are the existing executable integer definitions. The previously
checked carry receiver proves that, for `k >= 2`, a nonzero carry supplies
a successful diagonal checker at `k` or `k+1`. Its selector chooses the
successful index by running the first checker.

## 2. Denominator-scaled residue extraction

For every integer `n` and positive integers `p,q`,

\[
\boxed{(n\mathbin{\mathrm{div}}q)\bmod p
=\left\lfloor\frac{n\bmod(pq)}q\right\rfloor.}
\]

Indeed, write `n = a p q + r` with `0 <= r < p q`. Division by `q`
gives `a p + floor(r/q)`, where the last term lies in `[0,p)`.
Consequently

\[
\boxed{t_k\bmod p\ne0
\iff Q_k\le N_k\bmod(pQ_k).}
\]

`Zeta7ResidueWitness.lean` implements the right side as
`roundedResidueCheck k p` and proves the equivalence. Primality is not
needed. This also explains why a congruence for `A_J` modulo `p` alone
does not determine the rounded residue: the relevant modulus includes
the entire rounding denominator.

## 3. Exact zero-carry window

Define the rational quantities

\[
s_k=\{k!L_{k^2}+\tfrac12\},\qquad
\varepsilon_k=(k+1)!
\bigl(L_{(k+1)^2}-L_{k^2}\bigr).
\]

The fractional part has the exact remainder formula

\[
s_k=\frac{N_k\bmod Q_k}{Q_k}.
\]

Subtracting the consecutive floor decompositions gives

\[
(k+1)s_k-\frac k2+\varepsilon_k
=\Delta_k+s_{k+1}.
\]

Since `0 <= s_(k+1) < 1`,

\[
\boxed{\Delta_k
=\left\lfloor(k+1)s_k-\frac k2+\varepsilon_k\right\rfloor.}
\]

Thus the precise vanishing condition, including both endpoint conventions,
is

\[
\boxed{\Delta_k=0\iff
\frac{k/2-\varepsilon_k}{k+1}\le s_k<
\frac{k/2+1-\varepsilon_k}{k+1}.}
\]

The interval has width `1/(k+1)` and center
`1/2 - epsilon_k/(k+1)`. `Zeta7CarryWindow.lean` proves these identities
over the actual rational endpoints. It also proves that cofinal escape
from these windows is equivalent to the existing cofinal carry condition.
No equidistribution assumption is hidden in the identities.

## 4. Every carry can be detected by the next-index modulus

Here is a useful strengthening of the prime-indexed sufficient target.
For `k >= 2`, the established diagonal width estimate gives

\[
0\le\delta_k:=k!(x-L_{k^2})<\frac1{k+2}.
\]

The correction satisfies

\[
\varepsilon_k=(k+1)\delta_k-\delta_{k+1},
\qquad
-\frac1{k+3}<\varepsilon_k<\frac{k+1}{k+2}.
\]

In particular `-1 < epsilon_k < 1`. Combining this with the exact identity
in section 3 and both fractional-part bounds yields

\[
-\frac k2-2<\Delta_k<\frac k2+2.
\]

For `k >= 2`, the left lower bound is at least `-(k+1)` and the right
upper bound is at most `k+1`. Therefore

\[
\boxed{-(k+1)<\Delta_k<k+1.}
\]

The defining recurrence also gives

\[
\Delta_k\equiv t_{k+1}\pmod{k+1}.
\]

The only multiple of `k+1` in the strict carry interval is zero, so

\[
\boxed{\Delta_k\ne0\iff t_{k+1}\bmod(k+1)\ne0
\iff Q_{k+1}\le N_{k+1}\bmod((k+1)Q_{k+1}).}
\]

This equivalence uses **all** indices. It preserves the original cofinal
carry obligation exactly, while replacing two consecutive rounded values
by a single explicit residue inequality. Proving that this inequality
holds at arbitrarily large indices remains open.

The converse from irrationality to cofinal carries also has an exact proof.
Let `E_k = k!x - t_k`. The floor decomposition gives

\[
E_k=\delta_k+s_k-\tfrac12,
\qquad |E_k|<\tfrac34\quad(k\ge2).
\]

If a carry vanishes, `E_(k+1) = (k+1) E_k`. But the already proved generic
factorial-separation theorem supplies arbitrarily large `k` with
`|E_k| > 1/(k+2)` when `x` is irrational. Such a vanishing carry would give

\[
|E_{k+1}|>\frac{k+1}{k+2}\ge\frac34,
\]

contradicting the strict bound. `Zeta7CarryEquivalence.lean` implements this
argument. The aggregate target therefore exports the full equivalence

\[
\boxed{\operatorname{Irrational}(\zeta(7))
\iff\forall N\ \exists k\ge\max(N,2):
Q_{k+1}\le N_{k+1}\bmod((k+1)Q_{k+1}).}
\]

This establishes equivalence of the obligations; it supplies no inhabitant
of the cofinal residue condition.

## 5. Prime specialization and its limitation

For every positive natural `p`, without needing primality,

\[
\Delta_{p-1}\bmod p=t_p\bmod p.
\]

`Zeta7PrimeCarry.lean` proves the more general divisor bridge and connects
cofinally many primes satisfying `p` not dividing `t_p` to the actual
irrationality receiver. This prime restriction remains a sufficient
condition; it is not asserted equivalent to unrestricted cofinal carries.

There is a concrete obstruction to making the prime restriction universal
for factorial rounding. Consider the different constant

\[
y=\sum_{m\ge2}\frac1{(2^m)!}.
\]

For every integer `k >= 2`, the tail after truncation at denominator `k!`
is positive and bounded by

\[
0<k!\sum_{2^m>k}\frac1{(2^m)!}
\le\sum_{n\ge k+1}\frac{k!}{n!}<\frac1k.
\]

For the strict final bound, the first term is `1/(k+1)` and the successive
ratios are at most `1/(k+2)`, giving at most
`(k+2)/(k+1)^2 < 1/k`. If `y=a/b` were rational, choosing `k >= max(b,2)`
would make both `k!y` and its finite factorial truncation integral, while
their difference lies strictly between zero and one. Hence `y` is
irrational.

For an odd prime `p`, no power of two equals `p`. Every factorial term
included in the truncation therefore has denominator index below `p`,
so `p!/(2^m)!` is divisible by `p`. The remaining tail is below
`1/p < 1/2`. The nearest integer `T_p` to `p!y` thus satisfies

\[
T_p=\sum_{2^m<p}\frac{p!}{(2^m)!}\equiv0\pmod p
\]

for every odd prime. This is a counterexample to a generic prime-only
factorial detector for irrationality, not a counterexample concerning
zeta(7). An actual prime-subsequence argument here needs arithmetic of
the zeta Euler coefficients.

## 6. Finite arithmetic and computation

The previously checked value is `t_5 = 121`, so its prime residue is one.
Exact rational evaluation of the positive Euler expression gives

\[
t_7=5082\equiv0\pmod7,\qquad
t_{11}=40250076\equiv9\pmod{11}.
\]

`Zeta7FastEuler.lean` supplies a proof-oriented replacement of the recursive
Pascal binomial coefficient by its factorial formula, with an explicit
zero branch when the lower index is larger. It proves equality with the
original Euler numerator before using ordinary Lean `decide` for these
two finite values. Native evidence, when obtained, must bind the exact
revision containing these theorem bodies; the exploratory rational
calculation alone is not Lean verification.

The `p=11` residue supplies a checker witness at `k=10` or `k=11`, extending
the finite witness range beyond the existing `k=4` seed. Any such finite
extension remains distinct from cofinal success.

## 7. Direct prime-cut arithmetic of the Euler numerator

`Zeta7PrimeCut.lean` addresses the actual Euler coefficients, independently
of the logical carry receivers. For every odd prime `p` and cutoff
`p <= J < 2*p`, it proves

\[
\boxed{A_J\equiv
64\,2^{J-p}\left(\frac{J!}{p}\right)^7\pmod p.}
\]

In the double sum defining `A_J`, a denominator `r+1` other than `p`
leaves a factor of `p` in `J!/(r+1)`. When `r+1=p`, the binomial
coefficient `choose j (p-1)` is divisible by `p` for
`p <= j <= 2*p-2`. Only `j=r=p-1` survives. Its sign is positive,
and its power of two is `2^(J-p)`.

The module proves both the equality in `ZMod p` and the integer congruence,
with no cofinal hypothesis. It stops before the denominator valuation
and growth estimates in the earlier paper. The congruence does not by
itself control the rounded residue modulo the larger denominator-scaled
modulus in section 2.

## 8. New diagonal prime-power consequence (paper proof only)

The preceding prime-cut lemma uses primes of the same size as the Euler
cutoff. In the actual prime-indexed rounding test, the cutoff is `J=p^2`.
The positive Euler expansion gives a separate exact statement at this
cutoff. This section is a paper derivation, not part of the compiled Lean
endpoints in the present batch.

Fix a prime `p>7`. In the localization of the rationals at `p`,

\[
\boxed{v_p(L_{p^2})=-14,\qquad
p^{14}L_{p^2}\equiv\frac{32}{63}\pmod p.}
\]

To see this, expand

\[
H_6(n)=\sum_{1\le i_1\le\cdots\le i_6\le n}
\frac1{i_1\cdots i_6}.
\]

For `n<p^2`, each of the seven factors `n,i_1,...,i_6` has `p`-adic
valuation at most one, so each summand in the positive Euler expression
has valuation at least `-7`. At `n=p^2`, the single tuple with all six
indices equal to `p^2` contributes

\[
\frac{64}{63\,2^{p^2}p^{14}}.
\]

Every other tuple has total denominator valuation at most thirteen.
Multiplying the entire finite sum by `p^14` therefore leaves exactly the
displayed term modulo `p`. Fermat's congruence gives
`2^(p^2) = 2 (mod p)`, and `32/63` is a nonzero residue for these primes.
This proves the exact valuation as well as the congruence.

Put `u_p = p! L_(p^2) + 1/2`, the actual rational whose floor is `t_p`.
Since `p! = p (p-1)!`, Wilson's congruence gives

\[
\boxed{v_p(u_p)=-13,\qquad
p^{13}u_p\equiv-\frac{32}{63}\pmod p.}
\]

Here Wilson's congruence follows by pairing each nonzero residue with
its multiplicative inverse; only `1` and `-1` remain. The added half
vanishes after multiplying by `p^13` and reducing modulo `p`.
In particular, the lower endpoint being rounded is not an exact
half-integer at these prime indices.

If `u_p=a/b` is in lowest terms with `b>0`, then `v_p(b)=13`, and

\[
t_p\bmod p=\left\lfloor\frac{a\bmod(pb)}b\right\rfloor.
\]

The standard exact recovery modulus `pb` therefore has `p`-adic exponent
fourteen. Its other prime factors still matter. This describes this
recovery formula; it is not a lower bound on the information needed by
every conceivable alternative argument.

The leading unit residue alone leaves the quotient residue undetermined:
replacing `u_p` by `u_p+m`, for an integer `m`, preserves that leading
residue and valuation but changes the floor by `m`. This is a limitation
of the congruence information, not a replacement of the actual zeta
sequence. Cofinal quotient nonvanishing remains unproved.

## 9. AHVRPNT bridge still required

The existing AHVRPNT donor states a fixed-test prime-to-zero reconstruction
limit. Its quantitative source controls a specified response approximation
on compact sets. Neither inspected interface supplies nonvanishing of the
denominator-scaled residues in section 4, nor cancellation for prime sums
weighted by the selected rounded residues in section 5.

Arbitrarily accurate reconstruction is available in principle; it does
not itself establish separation from the integer blocks. The missing
step is a theorem for these actual Euler/factorial residues. No claim is
made that AHVRPNT cannot imply such a theorem; no applicable implication
has been derived here.

The prior source analysis and exact AHVRPNT references remain in
[`ZETA7_AHVRPNT_CARRY_BRIDGE.md`](ZETA7_AHVRPNT_CARRY_BRIDGE.md).

## 10. Worker 7/8 evidence scope

The user assigned workers `leaner-e-07` and `leaner-e-08` for this work.
The ordinary scheduler supports immutable requests for the same source,
package, and target on these workers. Publication acknowledges submission;
execution and completion require matching native observations.

The inspected operational contract records the production coordinator as
unconnected and the strict dual-compiler protocol as
`SEPARATE_NOT_CONNECTED`. The provider's intended dual protocol requires
two checks inside one registered worker attempt, with registration,
environment, audit, and admission bindings. Two ordinary worker results
do not instantiate that protocol. Compatible cache restoration may also
satisfy an ordinary work check without a second fresh elaboration.

Accordingly, worker 07/08 results are recorded as separate native work
checks. They do not establish production dual admission, final
certification, database admission, or a published theorem binary.

Operational references inspected for this batch:

- [Test CI workflow](https://github.com/randogelist/test/blob/729176b87c2fc62aaedd3cf76bec680b7a5c5c4c/CI_WORKFLOW.md)
- [Test machine contract](https://github.com/randogelist/test/blob/729176b87c2fc62aaedd3cf76bec680b7a5c5c4c/ci/workflow.json)
- [Provider dual-work specification](https://github.com/randogelist/workflows-paradise/blob/286f544daf68c3dbb0aba5f3493f105d92157d78/API/spec/workflow.json)
- [Provider state](https://github.com/randogelist/workflows-paradise/blob/286f544daf68c3dbb0aba5f3493f105d92157d78/CURRENT_STATE.json)

No assistant-local Lean, Lake, kernel audit, hashing, or fallback execution
is part of this batch. The provider observation has not been adopted as a
new consumer pin.
