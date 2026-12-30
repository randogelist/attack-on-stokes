# Verified lower bound for the Collatz density

30 December 2026 · Leaner-02 · Lean 4.33.0

## Unconditional result

Let $A(X)$ count the positive integers $n\le X$ whose ordinary Collatz orbit reaches 1. The map sends an even $n$ to $n/2$ and an odd $n$ to $3n+1$. The theorem [Averaged.ordinary_density](LayerBound.lean) proves

$$
\lim_{X\to\infty}\frac{A(X)}{X}=\delta,\qquad
\boxed{\frac{1}{8\ln(4/3)\,4^{3^{T-1}}}\le\delta\le1,\quad T=2^{5694}.}
$$

This proves an explicit positive lower bound. The exact density is unknown. The estimate alone does not give density one or convergence of every orbit.

The [original local proof](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Trimmed/Bound.lean) chooses $T=50000+\lceil4\,\mathrm{lossConstant}\rceil$. Here are the successive bounds in this package. Smaller $T$ means a stronger guarantee.

| Proof | Starting depth $T$ |
|---|---:|
| [Single coefficient order](SharpOrdinary.lean) | $2^{493253}$ |
| [Successive orders](LadderBound.lean) | $2^{258780}$ |
| [Weighted carries and a narrower counting window](EnergyBound.lean) | $2^{6716}$ |
| [Summed offset bounds](LayerBound.lean) | **$2^{5694}$** |

The last step uses order eleven of the coefficients to obtain order nine of the joint estimate. The new depth is smaller by a factor $2^{253086}$ compared with the previous twelve-stage proof. The density guarantee is still extremely small. See [the new calculation](Weighted-carries.md) and [the previous calculation](Local-estimate.md).

The same [Lean file](LayerBound.lean) also proves uniqueness of the limit with the strict bound $\delta>1/D$, for $D=3\cdot4^{3^{T-1}}$. For every sufficiently large $X$ there exists a finite time budget by which more than $X/D$ starts through $X$ have reached 1.

## Larger target and exact open hypothesis

The proposed bound $\delta>45/2^{54590}\approx2.66532\cdot10^{-16432}$ is **conditional**. The theorem [improved_of_construction](RidgeRecords.lean) has the following explicit hypothesis.

~~~lean
∀ᶠ n : ℕ in atTop, ∃ a : Families n 1, Nonempty (Records a)
~~~

The missing construction has to provide the weighted sources, prefixes, continuations and visits for all sufficiently large cutoffs $N=1000000n$, with the estimates in [Families](RidgeAssembly.lean) and the orbit data in [Records](RidgeRecords.lean). This includes the refined block constraints and distinct histories. Banthia's external libraries were unavailable in this worker's pinned cache. The existing external count by itself does not provide this strengthened input.

Lean checks the numerical estimates, the 192 short return comparisons, removal of possible longer collisions, the weighted sum and the passage to ordinary density. This proof uses neither the external C++ search nor the full NoReturn assumption. [Section 8 of the research note](Density-bound.md) describes the argument. An alternative sufficient input in [HarmonicLimit](HarmonicLimit.lean) is the eventual inequality

$$
2^{54590}\sum_{\substack{399999n<k<1000000n\\k\ {\rm odd},\ k\ {\rm reaches}\ 1}}\frac1k \ \ge\ \frac{165}{8}.
$$

## Native verification record

- Base revision [2c3f98d389c222d83b460e896d1293f039b49034](https://github.com/randogelist/attack-on-stokes/blob/2c3f98d389c222d83b460e896d1293f039b49034/Local_bin/CollatzDeltaOne/CollatzDeltaOne/Positive/Trimmed/Check.lean) in an isolated copy on E: under the Leaner-02 account. No GitHub changes.
- Lean 4.33.0 for Linux x86-64, commit d8b18978322de05a8f3dba51ef03cf5461676c17. Lake restored the pinned dependencies from the worker cache and reported 8,780 up-to-date jobs. Imported dependencies were reused. The 34 added modules were each compiled from source in dependency order.
- [Complete final compiler output](Lean-check-34.txt) records 34 passes and 58 axiom reports. The reported dependencies are subsets of propext, Classical.choice and Quot.sound. Both principal theorems use exactly those three. The external construction remains a theorem parameter in the conditional result.
- Ten warnings say a large power exceeded the evaluation threshold. The proofs use symbolic powers. All checks exited successfully. Linter checks were disabled. This run did not include a separate kernel replay of the cached dependencies.
- The 34 Lean sources and two replay scripts were compared byte for byte with the worker files. The archive contains the additional sources and supporting material. It omits the repository checkout, cached dependencies and binaries.

### Repeating the check

Use an isolated copy of the pinned project with its matching toolchain and worker cache. Restore the base from Local_bin/CollatzDeltaOne with the cache and restoration flags enabled.

~~~sh
lake --no-cache --no-build build +CollatzDeltaOne.Positive.Trimmed.Check:leanArts
~~~

Place the 34 supplied Lean files in CollatzDeltaOne/Positive relative to that directory. Run [recheck.sh](recheck.sh) with Bash from the same project directory, keeping [guard.py](guard.py) next to the script. It uses the native Mathlib433 and project library paths, sets four Lean threads and applies time and memory limits to each new compilation.

The original arithmetic and full-search logs describe separate calculations. The arithmetic log predates the twelve-stage improvement. [Lean-check.txt](Lean-check.txt) records the earlier 18-module replay. The final compiler log is the verification record for the improved depth.
