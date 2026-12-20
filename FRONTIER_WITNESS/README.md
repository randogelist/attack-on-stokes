# FRONTIER_WITNESS

**Prelean source for Lean 4.33.0 · Pre-fix round 1 · 20 December 2026**

Use `FRONTIER_WITNESS.FiniteMatrix` for the unconditional numerical matrix statements. This module imports the integer table, logarithmic placement proof and matrix arguments. `FRONTIER_WITNESS.Finite` adds all arithmetic claims about the same integers. `FRONTIER_WITNESS.Moving` takes two estimates for ordinary primes. The combined endpoint and the simultaneous 16-point corollary are in `FRONTIER_WITNESS.main`. All declaration names below are in the namespace `FrontierWitness`.

**Evidence.** The first native check on Leaner-08 at [ad7afbea4497](https://github.com/randogelist/attack-on-stokes/commit/ad7afbea4497609cd6494b3a543bbc76ad0bbb7c) built the prime certificates, placement, Fourier and matrix-order modules. It exited with code 1 before the combined target completed. The corrections below await native verification. Both analytic estimates remain to be supplied for an unconditional Lean result. The application to OZDI also requires a separate vanishing implication.

## Statements

| Declaration | Conclusion | Inputs beyond the imported library |
|---|---|---|
| `FRONTIER_WITNESS_MOVING` | Ordered roots, progression, growth, cell placement and $\lVert V^*V-I\rVert_{2\to2}\le 16/(\log X)^D$ | `UniformThetaSaving`, `TwoFormSieve` |
| `FRONTIER_WITNESS_GRID` | Both finite matrix estimates for any 16 points with the prescribed logarithmic placement | `FineCells X r` |
| `FRONTIER_WITNESS_FINITE_MATRICES` | Fourier and centered jet bounds at the 16 explicit nodes | None |
| `FRONTIER_WITNESS_ARITHMETIC` | 16 explicit prime roots, their interval, congruences and $F(r)>1024r$ | None |
| `FRONTIER_WITNESS_FOURIER` | $0.997I\preceq V_{16}^*V_{16}\preceq1.003I$ | None |
| `FRONTIER_WITNESS_JET` | $\lvert\det C_{16}\rvert>2^{-479}$ and $\sigma_{\min}(C_{16})>2^{-539}$ | None |
| `FRONTIER_WITNESS_SIGMA` | $\lVert C_{16}v\rVert_2\ge 2^{-526}\lVert v\rVert_2$ | Arbitrary real vector $v$ |
| `FRONTIER_WITNESS_ENERGY` | $\sum_j(C_{16}v)_j^2\ge2^{-1052}\sum_i v_i^2$ | Arbitrary real vector $v$ |
| `FRONTIER_WITNESS_INJECTIVE` | The centered matrix is injective on real vectors | None |
| `FRONTIER_WITNESS_FINITE` | Arithmetic, Fourier and centered jet conclusions together | None |
| `FRONTIER_WITNESS_MOVING_16` | The same 16 moving points satisfy the decay bound and both finite matrix estimates | Both prime estimates and the indicated parameter ranges |
| `FRONTIER_WITNESS` | Moving theorem and concrete finite example | Both prime estimates |

Here $F(p)$ is the least prime divisor of $2^p-1$. The root predicate excludes predecessors among primes at least 3. The code reuses the project definitions `PrimeSeedAdmissibility.primeStep` and `PrimeSeedAdmissibility.IsPrimeRoot`.

### Matrix conventions

Take $t_j=\log_2(r_j/X)$, $s_j=(\log 2)t_j$. The matrices use zero-based indices.

$$
V_{jm}=d^{-1/2}\exp(2\pi\mathrm i m t_j),
\qquad C_{j,4k+m}=s_j^m\exp(-2k s_j),\qquad 0\le k,m\le3.
$$

The Fourier norm uses `Matrix.Norms.L2Operator`. The two inequalities in `Loewner16` use the positive semidefinite order `MatrixOrder` and real multiples of the identity via the algebra map. The real matrix $C$ is in centered coordinates. Its lower bound does not apply directly to the unscaled raw arithmetic columns.

`SigmaBound C` asks for a real constant $c>2^{-539}$ such that $c\lVert v\rVert_2\le\lVert Cv\rVert_2$ for every real vector. This is the variational characterization of the minimum singular value. The witness $c=2^{-526}$ also gives the squared bound. No numerical eigenvalue computation enters the argument.

### Finite proof structure

1. **Primes.** At $X=2^{50}$ and $q=18480^2$, `PrimesData` lists the 16 values. `PrimesCore` checks Lucas witnesses for the full factorizations of $r-1$. A nontrivial residue at the odd part of $r-1$ excludes every odd prime predecessor. Each `PrimesBlock` covers four roots. For each root eight groups of 64 checks exclude $2kr+1$ for $1\le k\le512$ as its successor. The source uses binary modular powers with a 52-bit exponent bound.
2. **Positions.** `Placement` reduces the log test to $2^{800+j}<r_j^{16}$ and $2048r_j^{16}\le2049\cdot2^{800+j}$. The bound $\log(2049/2048)\le1/2048$ implies the cell tolerance $1/16384$. `Geometry` gives $s_j-s_i\ge(j-i)/24$ for $j>i$.
3. **Fourier.** `DFT` proves orthogonality on a translated grid. `Series` and `Perturbation` expand the difference after centering frequencies. With $b=\pi(d-1)\varepsilon/2<1$, dropping factorials gives the Gram error $(1-b)^{-2}-1$. At $d=16$ the code uses $b\le29/20000$. `Loewner` converts the error into matrix order.
4. **Determinant.** `JetDetComparison`, `JetDetChain`, `JetDetVandermonde` and `JetDet` give an alternative to the limiting argument in the paper. Subtract adjacent rows and compare the resulting increments by monotonicity in each row. Differentiating each remaining block gives a triangular column operation and a common nonnegative exponential shift. The 16-step product of the diagonal factors is $12^4\,768^{16}$. The ordinary Vandermonde contributes the spacing factor $24^{-120}$ after cancellation of the factorials. Undoing the row weights costs at most $2^{96}$.
5. **Gain.** `Sigma` bounds every cofactor by $15!<2^{41}$. The adjugate identity bounds each coordinate of $v$ by $2^{524}\lVert Cv\rVert_2$. Taking the Euclidean norm costs another factor of four. `Window16` combines the matrix estimates without any prime hypotheses.

### Moving proof structure and outstanding inputs

Fix $M>0$ divisible by 4, $A\ge0$, $C,D>0$. The threshold in $X$ precedes the choice of $k\ge2$, $q=M^k\le(\log X)^A$ and $1\le d\le(\log X)^C$. The desired cell width is $\varepsilon=(\log X)^{-(C+D)}$. The following are ordinary prime estimates passed explicitly to the function that builds the frame.

- `UniformThetaSaving` in `Spine/SupplySW.lean` is the Siegel–Walfisz bound $|\theta(u;q,a)-u/\varphi(q)|\le K u/(\log u)^J$ for every fixed pair of natural exponents $H,J$, uniformly in $1<q\le(\log u)^H$ and reduced classes $a$.
- `TwoFormSieve` in `Spine/SupplyPairs.lean` is a translated upper sieve. Write $L=\log(2X)$. For every fixed $T>0$, intervals $(y,y+h]\subseteq(X,2X]$ of length $h\ge X/L^T$ and positive $q,m$ with $qm\le L^T$, let $S$ contain the primes $r\ge3$ in the interval with $r\equiv1\pmod q$. At most $K(1+\log L)^2 h/(qL^2)$ members of $S$ have $mr+1$ prime. At most that quantity divided by $m$ have $r=qms+1$ with $s$ prime.

`SupplySetup`, `SupplyCover` and `Supply` obtain a surviving root by counting three exclusions. The interval of length $H=X\log(2)\varepsilon$ inside a cell has more than $3N$ prime candidates, where $N=H/(8qL)$. Small predecessors, large predecessors and slow successors each cost at most $N$. The survivor satisfies $F(r)>r\sqrt{\log r}$. In `Spine/Moving`, $b\le2/(\log X)^D$ and the Gram error is at most $8b$ once $b\le1/2$.

The fixed-ratio project window alone does not give the needed shrinking intervals. The note in `Paper.md` records the classical argument. The prelean source isolates the two missing analytic proofs at their ordinary-prime statements. Neither binder assumes the desired root supply, matrix estimates, RH or GRH.

## Pre-fix round 1

The original 153 theorem and lemma headers agree with the first archive after whitespace normalization. The new combined finite matrix theorem is the only additional theorem. Only the implementations of `rowFunctional`, `residue` and `scan` changed among existing definitions. The matrix conventions, constants and moving hypotheses are unchanged.

- The finite matrix module reaches 15 project modules including itself. All its external Lean imports are Mathlib modules. The Lake package still uses the shared sibling projects for the other targets.
- The Fourier proofs specify the finite and infinite sum indices, the scalar field of the spectral bound and the inequality needed to bound the drift. The determinant proof specifies the linear map, derivative functions and row and column factors.
- The arithmetic proofs now state the binary recursion types and the range of each of the eight 64-multiplier blocks. The sieve estimates use explicit products when clearing denominators.
- On separate test copies, the checker rejected a changed root index, a shifted multiplier range, an incorrect Lucas exponent, a prime-root import in the matrix module and an added axiom. Both integer checks succeeded on the delivered data.

## First native check and corrections

The seven diagnostics came from three modules. `Sigma` now combines exponents using power identities and compares the positive powers by monotonicity. `JetDetVandermonde` uses direct comparisons between `Fin.castSucc` and `Fin.succ`. `SupplySetup` qualifies `Finset.mem_sdiff` to distinguish it from the filter lemma. The downstream determinant comparison also scopes a larger exponent limit to the theorem that evaluates $2^{479}$. All statements and assumptions are unchanged.

## Integration and checks

The archive is laid out for the [project source snapshot](https://github.com/randogelist/attack-on-stokes/tree/d2d9a368ffe31b32074be5444f51af955c83cbe0). The package directory is a sibling of `attack-on-primes` and `LeanCutout`. Its manifest uses the existing path packages `AttackOnPrimes` and `NativeMathlib433`. The archive contains only source and supporting data. It does not vendor these dependencies or compiled objects.

`FRONTIER_WITNESS.Checks` is an inspection module for a future authorized native check. It includes the statement definitions, declaration types and dependency print commands. The upstream seed package contains a record-specific primality assumption. Only generic prime-factor facts are intended here. The native dependency report must be reviewed before claiming verification.

`StaticChecks.txt` records the source-level checks. `StaticChecks.mjs` walks local imports and checks the rational margins. `CheckNodes.mjs` reads the exact certificates from the Lean files. `IntegerChecks.cjs` independently reconstructs the nodes and verifies an alternative primality criterion and higher-power placement inequalities. These scripts check data and arithmetic only.

The finite readings detect a zero vector in the specified block. A proof that a numerical zeta relation forces those readings to vanish is outside the three selected bounds and remains open.
