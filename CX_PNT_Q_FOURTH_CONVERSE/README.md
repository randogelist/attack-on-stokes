# Fourth powers and the integrated explicit formula

> **UNCOMPILED** · [All 43 Lean modules](STATUS.md) await native verification. No CI admission was requested for this revision.

20 December 2026 · main · Lean 4.33.0 · pre-Lean source

For $C(N)=\prod_{p<N}p^{N-p}$, let $F(s)$ mean that every natural number $m\ge s$ satisfies

$$
(m^2+4)^{m^{10}} < m^{2m^{10}} C(m^4)^8 .
$$

The contour draft derives `CofinalTentShift` inside the package. Its three entry points separate the infinite tail, the finite extension to 6 and the claim that 6 is the first possible starting index under RH.

| Scoped target | Endpoint in the source | Finite reductions |
|---|---|---|
| `+CXFourthConverse.Contour.main:leanArts` | $\mathrm{RH}\iff F(32)$ and $\mathrm{RH}\iff\text{CX\_PNT\_Q\_FOURTH}$ | Neither finite check |
| `+CXFourthConverse.Contour.Six:leanArts` | $\mathrm{RH}\iff F(6)$ and $\text{CX\_PNT\_Q\_FOURTH}\iff F(6)$ | 26 rows, $6\le m<32$ |
| `+CXFourthConverse.Contour.Combined:leanArts` | $F(s)\iff(\mathrm{RH}\land 6\le s)$ for every $s\in\mathbb N$ | Prefix and failure at 5 |

The first target also includes `rh_iff_eventually` and `deficit_of_rh`. The latter uses RH to obtain the following estimate for every $m\ge32$.

$$
\log C(m^4)\ \ge\ \frac{m^8}{2}-\frac{993}{1000}m^6 .
$$

**Evidence.** All three targets await native Lean verification. No build was submitted for this revision. The source includes `#print axioms` requests for future worker readout. The [earlier E-02 result](https://github.com/randogelist/test/actions/runs/50598367483/job/156127543297) covers only the imported implication from `CX_PNT_Q_FOURTH` to ordinary RH at [its own revision](https://github.com/randogelist/attack-on-stokes/commit/3f3b117a555681b8e9b44b233d70973b107388d0). The equivalences supply no independent argument that RH holds.

## Source layout and checks

The package `CX_PNT_Q_FOURTH_CONVERSE` sits beside `OZDI_asym` and `rh-red` in [attack-on-stokes at the inspected revision](https://github.com/randogelist/attack-on-stokes/tree/99621cb01b4aa5ad839884cd2423d0fb6182b8d5). The manifest uses sibling paths. The archive contains the candidate package only. The new declarations use the namespace `Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp.Contour`. The analytic calculation can be isolated with `+CXFourthConverse.Contour.Spine.Assembly:leanArts`.

The internal imports resolve without cycles. A source scan found no explicit proof placeholders, new axioms or `native_decide` in the package. The two JavaScript checks in `checks/` reproduced their stored results. The sieve, the gcd filter and the 26 pairs of integer moments in the Lean source agree. The separate calculation gives $C(625)<2^{261110}$ and checks the comparison excluding 5. The corresponding kernel reductions have unknown native cost.

## Proof notes

- [CONTOUR.md](CONTOUR.md) follows the actual moving rectangle, edge estimates and residue signs.
- [ANALYTIC.md](ANALYTIC.md) explains the Perron limit, the zero sum and the numerical mass bound under RH.
- [SHARP.md](SHARP.md) derives the prime-power estimate and the finite arithmetic tests.
- [DERIVATION.md](DERIVATION.md) records the earlier variable-constant criterion.
