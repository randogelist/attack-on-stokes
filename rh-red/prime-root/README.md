# Uniform prime-root windows for RH-RED

**Prelean candidate · 20 December 2026 · Lean 4.33.0**

The archive adds `rh-red/prime-root` to [attack-on-stokes at 61c6eb9](https://github.com/randogelist/attack-on-stokes/tree/61c6eb9a376eb412c08753950c0498233ca5d092). Its relative Lake paths depend on that checkout. All earlier packages and default targets stay intact. The new source has had static checks only. Native elaboration, kernel checking and the axiom reports are pending.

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
   Here $q$ is even and $q^{16}\le y$ eventually, uniformly over the allowed powers.
5. For $x=e^U$, set $C=\varphi(Q)(\log4+4)+1$ and $N=\lfloor100Cx\rfloor+1$. The normalized weight through $x$ is at most $Cx\le0.01y$. The weight in $(x,y]$ is therefore at least $0.87y$, strictly above the nonroot bound. Since $y\le L(100C+1)x$, one may take $H_M=1+\log(L(100C+1))$ before choosing $A$.

## Integration and checks

[Data](RHRedPrimeRoot/Spine/Data.lean) calls `RHRedPrimeRoot.prime_window` at `P.N₀ * P.d`. [Radial](RHRedPrimeRoot/Spine/Radial.lean) feeds `data_of_uniform` to `radial_eventual` and specializes to $M=18480d$ for `fixedBound`. [main](RHRedPrimeRoot/main.lean) applies `RHInterchange.fromFixedBound`. The compact height estimate `RHNative.CompactPrimeError.star_inequality`, the coarse window and the radial identity still supply the arithmetic argument. The root window alone does not imply RH.

The Lake dependencies are `RHRedWeakPNT` and `AttackOnPrimes`. The new modules import only `Defs`, `Continuation`, `Projection` and `Saving` directly from the former, reaching 14 of its lower modules in total. The old `Fixed`, `Uniform`, `Window`, `Data` and `Radial` modules are excluded. `KTheta6N` remains in the inherited Lake manifest. The compact module `New.Data.DataExist` provides helper lemmas and still contains its own data constructor. The new radial proof calls the new constructor explicitly.

| Native target | Prepared checks |
|---|---|
| `+RHRedPrimeRoot.Spine.Window:leanArts` | Window and its analytic and arithmetic dependencies |
| `+RHRedPrimeRoot:leanArts` | Complete attachment and [eight interface examples](RHRedPrimeRoot/Checks.lean), guards against accidental imports of the old suppliers, and axiom reports for the window and `radialRH` |

The boundary example specializes the window to $M=4$, $k=2$ and $A=1$. For $W\ge16$ the modulus restriction drops out, leaving an actual root in the class $1\bmod16$ for every $U\ge W$ once the uniform cutoff is reached.

The first static revision restores the final ring normalization in the level comparison and uses Mathlib's interval sum identities for both Abel summation and the peak argument. The principal character estimate now proves the lower bound for $\sum_{n\le N}\log n$ by induction from $n(\log(n+1)-\log n)\le1$ for positive $n$. The zero case is handled separately.

Static comparison found the original `prime_window` signature and matching downstream source after the namespace and supplier changes. The new Lean files declare no axioms and contain no proof placeholders. [PrimeSeedAdmissibility](../../attack-on-primes/PrimeSeedAdmissibility.lean) declares a separate `RECORD_SEED_IS_PRIME` axiom. The generic predecessor proof references only earlier, general results. The native axiom reports must still be inspected for transitive assumptions. No result from the prior weak-PNT build certifies this candidate.

The adapted compact proof retains its [NOTICE](NOTICE) and [LICENSE](LICENSE).

