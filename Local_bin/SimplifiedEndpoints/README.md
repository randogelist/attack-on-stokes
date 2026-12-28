# Simplified Lean endpoints

Use `import SimplifiedZeta` for the odd-zeta analytic receivers and the finite ζ(7) certificates. Use `import SimplifiedEndpoints` to include the QQRH wedge theorems, Collatz finite-witness checker and Ising square-loop certificates as well.

The package includes the registered odd-zeta conditional receivers and the compiled ζ(7) finite denominator theorem. It also covers 11 of the 28 declarations in the separate unconditional register (all nine RemoteQQRH and both IsingFormula endpoints), plus 24 registered Collatz implications.

```lean
import SimplifiedZeta

#check SimplifiedZeta.harmonic_error_at_weight
#check OddZetaBridge.momentDet_seven
#check SimplifiedZeta.harmonic_error
#check ZetaSevenFarey.zeta7_denominator_ge_239
#guard ZetaSevenCertificates.check 238 ZetaSevenCertificates.fiveTermRow
#guard !(ZetaSevenCertificates.check 239 ZetaSevenCertificates.fiveTermRow)
```

Run the following from this directory. The Lake manifest pins Lean 4.33.0’s Mathlib dependency to `db584cd6d46c92f209a44c0f1c829460d327499d`.

```sh
lake exe cache get
lake build +SimplifiedZeta
```

Run `lake build` for the combined entry point. The `zeta/` subdirectory is also a standalone Lake package.

## What the Zeta proofs share

For an integer weight `s ≥ 2` and cutoff `N ≥ 1`, put `H = ∑_{n=1}^N 1/n^s`. A single proof gives

$$
0 \le \operatorname{Re}\zeta(s)-H \le \frac{1}{N(N+1)^{s-2}}.
$$

In Lean the weight is written `p + 2`, so `p = 3` selects ζ(5) and `p = 5` selects ζ(7). At five terms the respective bounds are `1/1080` and `1/38880`. The theorem applies directly to the rational harmonic sums used by the determinant construction and the Farey checker. [Series proof](zeta/ZetaNatSeries.lean) · [Harmonic error theorem](zeta/SimplifiedZeta.lean)

The general odd-weight receiver and the dedicated ζ(7) receiver use the same ζ(7) value, rational harmonic sums, moment determinants and circle energies. Four Lean equalities let clients move between their original definitions. The receivers share a contradiction between eventual growth at every sufficiently small positive rate and arbitrarily late upper bounds at smaller rates. Their original statements continue to require their respective analytic and packet inputs. [Definitions and equalities](zeta/OddZetaBridge.lean) · [Shared rate argument](zeta/OddZetaGrowth.lean)

For the finite certificate, any reduced or unreduced representation `p/q` with positive denominator lying strictly between adjacent Farey fractions `a/b` and `c/d` satisfies `q ≥ b + d`. The ζ(7) enclosure lies between `121/120` and `120/119`, so any such representation has `q ≥ 239`. The checker also supports variable certificate rows. Deriving irrationality by that route requires valid rows for arbitrarily large bounds. [Farey proof](zeta/FareyDenominatorCertificate.lean) · [Certificate checker](zeta/ZetaSevenCertificates.lean)

The QQRH package also shares one proof that the gamma prefactor is nonzero at regular points. The xi–zeta zero correspondence and the multiplicity lemmas use it in both directions. [Xi–zeta correspondence](qqrh/RiemannHypothesis/Xi/RiemannHypothesisBridge.lean)

## What changed

| Family | Original Lean lines | Revised Lean lines | Shared argument |
|---|---:|---:|---|
| Zeta special values | 1,166 | 1,051 | One weighted Dirichlet-series estimate, one Farey denominator argument and one growth contradiction. The revised count includes the new bridge theorems and Zeta entry point. |
| Ising | 2,643 | 1,384 | One interval proof propagates each dimension’s rational root bounds through the square-loop formula. A single rounding lemma then certifies all nine eight-decimal results for dimensions 3 through 11. |
| Collatz | 1,452 | 1,365 | The scalar contradiction specializes the three-row obstruction. The acceptance checker uses a single equivalence in both directions. Six digit-normalization branches share an induction step. |
| QQRH | 24,028 | 23,955 | The slope-13 exclusion implies every smaller wedge by monotonicity. The xi–zeta bridge shares the regular-point nonvanishing proof across its zero and multiplicity results. |

Counts are physical lines in the same source sets, including comments and blank lines, the Collatz CLI and the QQRH packet checks. The Ising vendor snapshot and build products are excluded from both sides. Including the eleven-line combined entry point, the package falls from **29,289 to 27,766 Lean lines**, a net saving of **1,523**.

The Collatz implication still requires a passing finite witness. The Ising theorem still certifies the numerical square-loop formula. For QQRH, the common wedge theorem has the same logical strength as the original slope-13 theorem. Each narrower wedge is contained in the slope-13 wedge, and the family includes slope 13 itself. [Equivalence proof](SimplifiedEndpoints.lean)

## Verification

The comparison loads the original and revised compiled modules into separate Lean environments. It checks each original public declaration’s name, owner, kind, universe parameters, statement and transitive axiom set. It also checks the bodies of public definitions. A second check compares the actual Lean expressions with `Expr.equal`. The Ising and QQRH consumer audits can be run with `lake env lean ising/Audit.lean` and `lake build +RemoteQQRHChecks` respectively.

The Zeta changes cover 247 original public declarations and 105 definition bodies. The checks include the original modules' generated equations, their owning modules and their transitive axioms. [Odd-zeta receivers, 127 declarations](verify/zeta-receivers-api.json) · [Finite certificates, 94 declarations](verify/zeta-finite-api.json) · [Xi–zeta bridge, 26 declarations](verify/zeta-analytic-api.json)

Together with the earlier checks, the receipts cover 884 original public declarations and 334 definition bodies. [Collatz, 434 declarations](verify/collatz-api.json) · [Ising, 159 declarations](verify/ising-api.json) · [QQRH wedge interface, 44 declarations](verify/qqrh-api.json)

The [verification programs](verify/) can compare two independently compiled library directories. The historical register identifies the baseline binaries by their original hashes.

The standalone Zeta package passed `lake --offline build` on Windows with the pinned Mathlib cache. A separate consumer checked the weight-two boundary, the five-term error bounds for weights five and seven, and the five-term row's acceptance at 238 and rejection at 239. On Linux, Lean 4.33.0 compiled the combined entry point against pinned compiled dependencies. A downstream consumer imported it and used the odd-zeta receivers, the ξ–ζ bridge and the original Ising and Collatz interfaces.

## Baselines

| Source | Pinned revision |
|---|---|
| Collatz-Final | `54c89bb7fce9680f6b60afb050cbfefa4887fb3d` |
| ISING_CRITICALITY | `ba79cd935b51c0025c06fd683ff482b6a984bb25` |
| QUASIQUASI-RIEMANN-HYPOTHESIS | `ae2d1401c94fa8d4c3c2d178d8a2965df0010718` |
| attack-on-stokes, `attack-on-zeta/` and `attack-on-zeta-odd/` | `8daa59e93eb331cc6c5c39a718ff6dca74c32d1d` |

The QQRH baseline uses the exact 111-module compile packet from `LeanCutout/CompilePackets/RemoteQQRH` at attack-on-stokes revision `8daa59e93eb331cc6c5c39a718ff6dca74c32d1d`. Its source manifest resolves the original project and dependency versions. The package includes the [RiemannHypothesis license](qqrh/RiemannHypothesis-Apache-2.0.txt).
