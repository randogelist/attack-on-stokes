# Uniform prime-root windows for RH-RED

**Lean 4.33.0 · 21 December 2026**

The full package passed its native build at `7dfc10426e`. The [standalone ERC comparison](ERC-7dfc10426e.md) records the source revisions, theorem, assumptions and counting method. The package uses relative Lake paths into this repository.

## Optimization status

**The lowest complete PrimeRoot export measured here contains 92,527,167 records** at [`7dfc10426e`](ERC-7dfc10426e.md). Reaching the 87 million range would require saving at least 4,527,168 more records in a standalone export of `RHRedPrimeRoot.radialRH : RiemannHypothesis`.

[Revision `428263cbe8`](https://github.com/randogelist/attack-on-stokes/tree/428263cbe88c59be5c91fc055c43b656d7ac9f4a/rh-red/prime-root) adds five replacements to the six used for the measured baseline. [Prepared](RHRedPrimeRoot/Prepared.lean) checks each replacement at the original type, then rebuilds the affected callers. It also compares two ways of deriving RH from the same `fixedBound` and selects the smaller dependency graph.

| Replaced lemma | New argument |
|---|---|
| `Data.abs_gridParam_le` | [Bound rows and blocks by the final weight](RHRedPrimeRoot/GridBound.lean) |
| `Data.hasGap_gridParam` | [Use the order of block centres](RHRedPrimeRoot/GridGap.lean) |
| `Data.paramsCorrespond_first_arrow` | [Apply symmetry to the first arrow](RHRedPrimeRoot/Arrow.lean) |
| `Data.exists_isSteep` | [Use rank differences](RHRedPrimeRoot/GridFurther.lean) |
| `groupCohomology.exists_div_of_norm_eq_one` | [Sum over one cycle of the generator](RHRedPrimeRoot/Hilbert90.lean) |

[Leaner 3](https://github.com/randogelist/test/actions/runs/50697357571/job/156438220589) built `RHRedPrimeRoot.Prepared` and selected `RHRedPrimeRoot.Receiver.fromFixedBound`. The checked intermediate proof used 142,288,992 compound nodes, down from 144,378,375 in its direct control. Both had the same three reported axioms. The job was cancelled during `RHRedPrimeRoot.main`, before the package checks and standalone export. **ERC for this revision is unmeasured.** The node difference cannot be subtracted from the baseline ERC.

[Main](RHRedPrimeRoot/main.lean) selects `.proofs` for the final pass. This mode keeps the prepared definitions, structures and named theorem statements fixed. It embeds a proof only at its original universe parameters and tries beta and zeta reduction on bodies of up to 8,192 distinct nodes. The experimental `.grid` and `.full` modes also rebuild selected definitions and structures. The final checks require the prime-root predicate, the fixed and uniform windows and the original conclusion.

### Optional lattice experiment

[Trials/LatticeLevel](RHRedPrimeRoot/Trials/LatticeLevel.lean) is uncompiled and outside the imports of `RHRedPrimeRoot.main`. It isolates the exceptional two-dimensional block of the Gram matrix and proves integrality factor by factor. The separate target `+RHRedPrimeRoot.Trials.LatticeLevel:leanArts` checks the statement against `IntegralPlace.exists_isLatticeLevel` and reports the two local compound-node counts. A future endpoint trial would add the pair `(IntegralPlace.exists_isLatticeLevel, IntegralPlace.latticeLevelByBlocks)` to the packing substitutions. Only a complete single-theorem export can establish the ERC change.

## Window supplied to RH-RED

A root is an odd prime $p$ for which **no** odd prime $r$ satisfies $\operatorname{minFac}(2^r-1)=p$. The source uses `PrimeSeedAdmissibility.IsPrimeRoot` from [PrimeRootDecomposition](../../attack-on-primes/PrimeRootDecomposition.lean).

Fix $M>0$ with $4\mid M$. The [window module](RHRedPrimeRoot/Spine/Window.lean) gives three interfaces in the namespace `RHRedPrimeRoot`.

| Declaration | Intended conclusion |
|---|---|
| `fixed_log_root_window` | There is $H_M>0$ such that for every natural $A$, for all sufficiently large $U$, every $k\ge2$ with $M^k\le U^A$ admits a root $p\equiv1\bmod M^k$ with $U<\log p\le U+H_M$. |
| `uniform_prime_root_window` | For each $A$ and all sufficiently large $W$, one cutoff works for every $k\ge2$ with $M^k\le W^A$ and every $U\ge W$. The same root condition holds with width $W$. |
| `prime_window` | The original RH-RED input restricts $U$ to $[W,W^A]$ and asks for a prime with the same congruence and $\log p\in[U,U+W]$. Project primality from the root witness and weaken the strict lower endpoint. |

The argument gives existence. It makes no claim of width $\log 2$, a density-one asymptotic or a prime number theorem in every residue class.

## Why the window should contain a root

Write $Q=M^2$, $q=M^k$ and $S(j)=\varphi(Q)\psi(j;Q,1)$. Both Chebyshev sums include their upper endpoint.

1. [Character](RHRedPrimeRoot/Spine/Character.lean) and [Convolution](RHRedPrimeRoot/Spine/Convolution.lean) use Abel summation, the divisor sum for $\log n$ and $L(1,\chi)\ne0$ for nonprincipal characters. [Principal](RHRedPrimeRoot/Spine/Principal.lean) treats the principal character by counting multiples in $\log(N!)$ and bounding omitted prime powers. [Fixed](RHRedPrimeRoot/Spine/Fixed.lean) sums over all characters at $Q$ to obtain
   $$\left|H(N)-\log N\right|\le C_Q,\qquad H(N)=\varphi(Q)\sum_{\substack{d\le N\\d\equiv1\bmod Q}}\frac{\Lambda(d)}d.$$
2. [Peak](RHRedPrimeRoot/Spine/Peak.lean) takes an integer $L$ with $\log L>20C_Q+10$. If $S(j)<0.90j$ throughout $[N,LN]$, the increments of $H(j)-S(j)/j$ are at most $0.90(\log(j+1)-\log j)$. Summing would contradict the preceding bound. Thus some $y$ in this interval satisfies $S(y)\ge0.90y$.
3. [Transfer](RHRedPrimeRoot/Spine/Transfer.lean) compares the two levels via character projection and the existing estimate for twists with $\chi^2\ne1$. Removing higher prime powers gives $|\varphi(q)\vartheta(y;q,1)-S(y)|\le0.02y$ uniformly for $q\le(\log y)^A$ at large $y$.
4. [Root](RHRedPrimeRoot/Spine/Root.lean) and [Predecessor](RHRedPrimeRoot/Spine/Predecessor.lean) use $r\mid p-1$. A nonroot $p\le y$ in this progression has a prime predecessor $r\le y/q$. If $r\nmid q$ then $rq\mid p-1$. Otherwise $r\le q\le y/q$ since $q^2\le y$. Each predecessor produces only one prime. [Counting](RHRedPrimeRoot/Spine/Counting.lean) bounds their total normalized weight by
   $$\varphi(q)\pi(y/q)\log y\le \frac12\cdot\frac32\cdot\frac{16}{15}\,y=0.80y.$$
   For $z=y^{15/16}$ the split at $z$ gives $\pi(y/q)\log z\le(\log4)y/q+z\log z$. Uniformly for $q\le(\log y)^A$, the last term is eventually at most $y/(10q)$. Thus $\pi(y/q)\log z\le 1.5y/q$. The factors above use $\varphi(q)\le q/2$ for even $q$ and $\log y=(16/15)\log z$.
5. For $x=e^U$, set $C=\varphi(Q)(\log4+4)+1$ and $N=\lfloor100Cx\rfloor+1$. The normalized weight through $x$ is at most $Cx\le0.01y$. The weight in $(x,y]$ is therefore at least $0.87y$, strictly above the nonroot bound. Since $y\le L(100C+1)x$, one may take $H_M=1+\log(L(100C+1))$ before choosing $A$.

## Integration and checks

[Data](RHRedPrimeRoot/Spine/Data.lean) calls `RHRedPrimeRoot.prime_window` at `P.N₀ * P.d`. [Radial](RHRedPrimeRoot/Spine/Radial.lean) feeds `data_of_uniform` to `radial_eventual` and specializes to $M=18480d$ for `fixedBound`. [Prepared](RHRedPrimeRoot/Prepared.lean) applies `RHInterchange.fromFixedBound` to obtain `directRH`. It checks the substitutions, including [cyclic Hilbert 90](RHRedPrimeRoot/Hilbert90.lean) and [the grid gap](RHRedPrimeRoot/GridGap.lean), then saves the result for [main](RHRedPrimeRoot/main.lean). A fresh compiler process runs [the packing pass](PrimeRootPacking.lean) and checks the theorem type, axiom set and window dependencies. [The structure pass](PrimeRootPacking/Bridge.lean) follows constructor fields and updates projections when a proof inside a field changes. The compact height estimate `RHNative.CompactPrimeError.star_inequality`, the coarse window and the radial identity still supply the arithmetic argument. The root window alone does not imply RH.

The Lake dependencies are `RHRedWeakPNT` and `AttackOnPrimes`. The new modules import only `Defs`, `Continuation`, `Projection` and `Saving` directly from the former, reaching 14 of its lower modules in total. The old `Fixed`, `Uniform`, `Window`, `Data` and `Radial` modules are excluded. `KTheta6N` remains in the inherited Lake manifest. The compact module `New.Data.DataExist` provides helper lemmas and still contains its own data constructor. The new radial proof calls the new constructor explicitly.

| Native target | Coverage |
|---|---|
| `+RHRedPrimeRoot.Spine.Window:leanArts` | Window and its analytic and arithmetic dependencies |
| `+RHRedPrimeRoot:leanArts` | Complete attachment and [eight interface examples](RHRedPrimeRoot/Checks.lean), guards against accidental imports of the old suppliers, and axiom reports for the window and `radialRH` |

The boundary example specializes the window to $M=4$, $k=2$ and $A=1$. For $W\ge16$ the modulus restriction drops out, leaving an actual root in the class $1\bmod16$ for every $U\ge W$ once the uniform cutoff is reached.

The axiom reports and single-root export for the measured revision agree on `propext`, `Classical.choice` and `Quot.sound`. The separate `RECORD_SEED_IS_PRIME` axiom in [PrimeSeedAdmissibility](../../attack-on-primes/PrimeSeedAdmissibility.lean) is absent from the exported theorem.

The adapted compact proof retains its [NOTICE](NOTICE) and [LICENSE](LICENSE).

## Dirichlet conductors

[HigherDirichlet](RHRedPrimeRoot/HigherDirichlet/main.lean) uses the radial estimate above conductor one. [FullDirichlet](RHRedPrimeRoot/FullDirichlet/main.lean) relates the primitive and all-character statements.

Two B-Tier papers give separate arithmetic tests. [Conductor returns](../../DAI/Conductor_Returns.md) proves recurrence in power intervals for five real primitive characters without a zero-location hypothesis. [Exact-conductor averages](../../DAI/Dirichlet_Conductor_Averages.md) isolates the primitive contribution before taking averages. Its criterion for conductors above one does not assume classical RH. The required bound remains open.
