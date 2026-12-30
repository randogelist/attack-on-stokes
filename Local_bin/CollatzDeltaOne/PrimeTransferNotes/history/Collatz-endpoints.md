# Collatz in Lean • analytical endpoints

> Historical checkpoint from December 2026. See the [frontier and current evidence](../README.md) for the later bounds.

**30 December 2026 · 17:28 CET · Source and run review**  
The strongest direct statement about all initial values in the inspected passes is a conditional density criterion. There are also unconditional quantitative estimates on selected orbits and representatives. None of the records inspected establishes termination for every positive integer.

## What passed

[Lean-passes.csv](Lean-passes.csv) lists 61 successful native target records for `randogelist/attack-on-stokes`, across 51 distinct module names and 49 scheduler runs. I matched the request, attempt, run, runner, package, target and source revision in the local Leaner bindings and terminal events. There were 57 successful build phases and 4 successful restores. These are counts of recorded checks. A build may reuse dependencies. At repository snapshot `44426cbf1`, 51 of the 61 target files matched their recorded revisions. The comparison covers only those files, without checking all transitive imports. Different targets in one run can have different outcomes.

| Package | Successful records | What the target supplies |
|---|---:|---|
| FastShell | 1 | Fast first hits for generated starts, conditional power lower bounds |
| NaturalClock | 2 | A finite counting problem, an upper bound and sufficient loss estimates for the lower bound |
| Zero density | 6 | Harmonic bounds for the inverse basin of a nonterminating value |
| Super-cofinal | 16 | First-return dynamics and conditional convergence criteria |
| Root Collatz package | 36 | Residue, defect, prime-support and harmonic-mass reductions |

The older valuation and adaptive-limit archives and the separate `Collatz-Final` repository have their own evidence. The RS20 module results below are partial build evidence. All are reported separately from the table. The public table omits private scheduler metadata.

## 1. The direct analytical criterion for full convergence

Write $C(n)=n/2$ for even $n$ and $C(n)=3n+1$ for odd $n$. Let $B$ be the positive starts whose ordinary orbit never reaches 1. Use harmonic weights

$$H_N=\sum_{1\le n\le N}\frac1n,\qquad
\mu_N(A)=H_N^{-1}\sum_{n\le N,\ n\in A}\frac1n.$$

For $n>1$ restart at the first ordinary iterate whose square is at most $n$. If none exists, the restart fails. Successful restarts strictly decrease the current value. Write $F_k$ for starts with $k$ successful restarts followed by first failure. Put

$$K(N)=\min\{k:N<2^{2^k}\},\qquad
L_N=\max_{0\le k<K(N)}\mu_N(F_k).$$

For **every bad value** $c$ and all $N,M\ge1$, the Lean theorem `DIRECT_BASIN_TERMINAL_BOUND` gives

$$\mu_N(\mathrm{Pred}(c))\le
M L_N+2\log_2(2c)\,2^{-M}+H_N^{-1}.$$

Here $\mathrm{Pred}(c)$ consists of positive starts which actually reach $c$. This bound itself needs no density conjecture. If $\liminf_N L_N=0$, take a subsequence realizing this limit for fixed $M$, then let $M$ grow. Every bad basin would have lower harmonic density zero.

**Conditional equivalence.** `ActualPredecessorDensity` asserts positive lower natural density of $\mathrm{Pred}(c)$ for each $c>0$ with $3\nmid c$. Under that premise the checked result is

$$\text{ordinary Collatz}\quad\Longleftrightarrow\quad\liminf_{N\to\infty} L_N=0.$$

In particular, a counterexample would force $L_N>\delta$ for some $\delta>0$ and all sufficiently large $N$. The outstanding estimate is cofinal smallness of the largest failure layer. A layer refers to failure over an entire infinite orbit. Observing no crossing up to a finite timeout cannot establish membership.

[Restart definition](https://github.com/randogelist/attack-on-stokes/blob/ea99c447ce81a3262f8e3ba7473e671f3e408165/attack-on-collatz/frontier-a-zero-density/Dagger/Restart.lean#L13-L24) · [Failure layers](https://github.com/randogelist/attack-on-stokes/blob/ea99c447ce81a3262f8e3ba7473e671f3e408165/attack-on-collatz/frontier-a-zero-density/ActualRestartProfileCore.lean#L68-L82) · [Basin estimate and equivalence](https://github.com/randogelist/attack-on-stokes/blob/ea99c447ce81a3262f8e3ba7473e671f3e408165/attack-on-collatz/frontier-a-zero-density/DirectBasinClosure.lean#L294-L379) · Checked target

## 2. A second route through the average valuation

Start the odd Syracuse walk at the odd part of $n$. Let $v(u)=v_2(3u+1)$ and $S(u)=(3u+1)/2^{v(u)}$. With $u_i=S^i(\mathrm{oddPart}(n))$ define

$$D(X,T)=2T-\mathbb E_{\mu_X}\!\left[\sum_{i<T}v(u_i)\right],
\qquad b(X)=\mu_X(B).$$

The estimate at finite cutoffs is

$$\log(6/5)\,T\, b(X)\le \log X+(\log 2)\,D(X,T).$$

**Three conditions are equivalent without a research hypothesis.**

1. For every $\epsilon>0$ there are arbitrarily large joint cutoffs $X,T$ with $\log X\le\epsilon T$ and $|D(X,T)|\le\epsilon T$.
2. The same holds with only $D(X,T)\le\epsilon T$. Equivalently, the harmonically weighted average valuation per step is at least $2-\epsilon$ at those cutoffs.
3. $\liminf_{X\to\infty} b(X)=0$, expressed in Lean by an epsilon condition at arbitrarily large cutoffs.

The lower bound $D(X,T)\ge-\log X/\log 2$ explains why a one-sided estimate suffices. The archive proves the equivalences. Establishing any one of the conditions is still open here.

For full convergence this package takes `MazurNaturalDensityInput`, the implication that **if any bad start exists, bad starts have positive lower natural density**. This differs in formulation from the per-target predecessor condition in Section 1. The [recorded result](https://github.com/randogelist/attack-on-stokes/blob/13a95fe67273ee19c3ce58ecb1bb313ea6d4ac0d/Local_bin/Collatz/Valuation/run-logs/RESULT.txt) reports Lean build, axiom audit and kernel replay passing. [One-sided bound](https://github.com/randogelist/attack-on-stokes/blob/13a95fe67273ee19c3ce58ecb1bb313ea6d4ac0d/Local_bin/Collatz/Valuation/OneSidedValuation.lean) · [Equivalences](https://github.com/randogelist/attack-on-stokes/blob/13a95fe67273ee19c3ce58ecb1bb313ea6d4ac0d/Local_bin/Collatz/Valuation/BadMassEquivalence.lean) · [Density premise](https://github.com/randogelist/attack-on-stokes/blob/13a95fe67273ee19c3ce58ecb1bb313ea6d4ac0d/Local_bin/Collatz/Valuation/NaturalDensity.lean#L86-L96)

## 3. Adaptive endpoint error and sparse representatives

**A geometric estimate.** Restrict to the [22 selected classes modulo 384](https://github.com/randogelist/attack-on-stokes/blob/13a95fe67273ee19c3ce58ecb1bb313ea6d4ac0d/Local_bin/Collatz/EndpointLimits/FrozenOrbitReduction.lean#L12-L18). Let $D_j$ consist of those starts whose shortcut orbit never falls below its start during the first $8j$ steps. The shortcut map halves the odd update immediately. For $j\ge1$,

$$\overline d(D_j)\le\frac{608}{6561}\left(\frac{6561}{8192}\right)^j,
\qquad d\!\left(\bigcap_j D_j\right)=0.$$

The bad set is exactly the saturation of this intersection, consisting of starts whose trajectories meet an orbit from that intersection. A small set of representatives can have many predecessors. The density estimate does not bound this enlarged set.

[Geometric bound](https://github.com/randogelist/attack-on-stokes/blob/13a95fe67273ee19c3ce58ecb1bb313ea6d4ac0d/Local_bin/Collatz/EndpointLimits/GeometricRefinement.lean#L396-L420) · [Budget](https://github.com/randogelist/attack-on-stokes/blob/13a95fe67273ee19c3ce58ecb1bb313ea6d4ac0d/Local_bin/Collatz/EndpointLimits/RepresentativeDensity.lean#L23-L30) · [Saturation](https://github.com/randogelist/attack-on-stokes/blob/13a95fe67273ee19c3ce58ecb1bb313ea6d4ac0d/Local_bin/Collatz/EndpointLimits/SaturationCore.lean)

**An error estimate.** Give the odd $u\le X$ weights proportional to $1/u$. Set $F(m)=S^{160m}(m)$, $Z=F^k(Su)$ and $\sigma=\sum_{i<k}160 F^i(Su)$. For $k\ge1$ put

$$R_a=v(u)-\frac1\sigma\sum_{i=1}^{\sigma}v(S^iu),
\qquad R_s=\frac{\sigma}{\sigma+1}R_a,\qquad
\epsilon_i(X,k)=\left\|\big(\mathbb E[R_i\mid Z]\big)_+\right\|_2.$$

The archived development bounds $\mathbb E[v^2]\le48$ and both errors by 10. For every $X>0$ and all sufficiently large $k$, uniformly in $X$,

$$|\epsilon_s(X,k)-\epsilon_a(X,k)|\le 13/k.$$

This proves convergence of the difference to zero. The open input is **individual vanishing** $\liminf_{X,k\to\infty}\epsilon_a(X,k)=0$, equivalently vanishing along a joint subsequence. For every $\eta>0$, at sufficiently large $X,k$ the development gives

$$\log_2(6/5)\Pr(Z\ne1)\le\epsilon_a(X,k)+2\eta,\qquad b(X)\le2\Pr(Z\ne1).$$

Thus individual vanishing gives lower logarithmic density zero for the bad set. With the predecessor-density assumption it gives ordinary Collatz.

[Error definition](https://github.com/randogelist/attack-on-stokes/blob/13a95fe67273ee19c3ce58ecb1bb313ea6d4ac0d/Local_bin/Collatz/EndpointLimits/EndpointFinite.lean#L15-L41) · [Comparison](https://github.com/randogelist/attack-on-stokes/blob/13a95fe67273ee19c3ce58ecb1bb313ea6d4ac0d/Local_bin/Collatz/EndpointLimits/StoppedEndpoint.lean#L195-L223) · [Mass bound](https://github.com/randogelist/attack-on-stokes/blob/13a95fe67273ee19c3ce58ecb1bb313ea6d4ac0d/Local_bin/Collatz/EndpointLimits/AdaptiveEndpoint.lean#L199-L204) · [Joint limit and open condition](https://github.com/randogelist/attack-on-stokes/blob/13a95fe67273ee19c3ce58ecb1bb313ea6d4ac0d/Local_bin/Collatz/EndpointLimits/EndpointLimits.lean) · [Closure](https://github.com/randogelist/attack-on-stokes/blob/13a95fe67273ee19c3ce58ecb1bb313ea6d4ac0d/Local_bin/Collatz/EndpointLimits/ProjectEndpointClosure.lean#L91-L137)

**Evidence boundary.** The [FIX3 audit](https://github.com/randogelist/attack-on-stokes/blob/13a95fe67273ee19c3ce58ecb1bb313ea6d4ac0d/Local_bin/Collatz/EndpointLimits/runtime_logs/Audit_build.log#L89-L98) reports 1,299 theorems under the standard axioms on Lean 4.33.0. The [24-module replay summary](https://github.com/randogelist/attack-on-stokes/blob/13a95fe67273ee19c3ce58ecb1bb313ea6d4ac0d/Local_bin/Collatz/EndpointLimits/validation/kernel_replay_summary.log) belongs to an earlier Lean 4.34.0 baseline. No aggregate FIX3 replay result was retained. [Version notes](https://github.com/randogelist/attack-on-stokes/blob/13a95fe67273ee19c3ce58ecb1bb313ea6d4ac0d/Local_bin/Collatz/README.md)

## 4. Counting orbits with controlled first hits

### NaturalClock

Let $A(N)$ count starts $N/2\le n<N$ with first hit time $t$ at 1 for the ordinary map, such that

$$4^j C^j(n)^3 < 3^j n^3 \qquad(1\le j\le t).$$

Every ordinary step is tested, including the rise at an odd input. It suffices to scan $t\le8(\lfloor\log_2N\rfloor+1)$. For every $N\ge2$,

$$\boxed{\lfloor\log_2 N\rfloor\,A(N)^2\le 32N^2.}$$

This is an unconditional $O(N/\sqrt{\log N})$ upper bound on this selected class. The matching lower bound remains conditional. [Definition](https://github.com/randogelist/attack-on-stokes/blob/c62073de0cf8a963d8e4a011bd2c1f3963106e41/attack-on-collatz/natural-clock/CollatzNaturalClock/Spine/Defs.lean#L8-L31) · [Scan](https://github.com/randogelist/attack-on-stokes/blob/c62073de0cf8a963d8e4a011bd2c1f3963106e41/attack-on-collatz/natural-clock/CollatzNaturalClock/Spine/Scan.lean) · [Upper bound](https://github.com/randogelist/attack-on-stokes/blob/c62073de0cf8a963d8e4a011bd2c1f3963106e41/attack-on-collatz/natural-clock/CollatzNaturalClock/main.lean#L24-L44) · Run 52359100797

**Two sufficient alternatives for the lower bound.** For central rows $d\le m$, $d^2\le4m$, $m\le16d^2$, put $u_k=m\,\mathrm{mass}(e,B,m,d,k)/4^m$. The mass counts parity words of length $2m$ passing prefix, suffix and residue tests, weighted by $3^s$ where $s$ counts ones in the final $2k$ bits.

* **One-sided variation.** Some fixed natural $B,D,J$ give $u_k-u_{k+1}\le D/((k+1)^2(k+2))$ for every $e$, all central rows and $J\le k<m$. The Lean pass derives the other two required estimates and reduces the two-sided order to this inequality.
* **One fixed anchor.** Fix $K\ge256$ and $B=264$. The development selects an exponent $e$ before $m,d$ and obtains $u_K\ge G=2{,}333{,}710{,}706{,}188$ for all late central rows. It would suffice for this one anchor to satisfy $\sum_{k=K}^{m-1}(u_k-u_{k+1})_+\le G-1$ uniformly on those rows. This preserves $u_m\ge1$ by telescoping. This total-loss condition requires no pointwise decay rate.

The Fourier alternative requires both recurrence and realization for the **same** envelope. None of these alternatives supplies its open premise.

[Mass](https://github.com/randogelist/attack-on-stokes/blob/cc1d6bab4f191bc499ec16580a292c2632709312/attack-on-collatz/natural-clock/CollatzNaturalClock/Spine/Mass.lean#L33-L61) · [Variation](https://github.com/randogelist/attack-on-stokes/blob/cc1d6bab4f191bc499ec16580a292c2632709312/attack-on-collatz/natural-clock/CollatzNaturalClock/Spine/Estimates.lean#L20-L28) · [Seed and loss](https://github.com/randogelist/attack-on-stokes/blob/cc1d6bab4f191bc499ec16580a292c2632709312/attack-on-collatz/natural-clock/CollatzNaturalClock/NaturalClosure/Spine/Reserve.lean) · [Implications](https://github.com/randogelist/attack-on-stokes/blob/cc1d6bab4f191bc499ec16580a292c2632709312/attack-on-collatz/natural-clock/CollatzNaturalClock/NaturalClosure/main.lean) · Run 52372906564

### FastShell

Every shell $[N/2,N)$ with $N\ge2$ has a nonempty generated family. For its members the ordinary orbit first reaches 1 by $5.52\log n$ steps, makes at most $1.58\log n$ odd steps, and stays below $N$ through the hit. It crosses every threshold $1\le b\le n$ by $5.52\log(n/b)+31$ steps. The separate strict generator stays below $n$ after the start through the hit.

The following **strict lower bounds** require a valid finite row certificate. The checked theorem takes `canonical.Valid` as an argument. Its definition specifies 99 rounds on 17,537,553 cells and the build does not verify the full table.

| Family | In $[N/2,N)$ | Below $N$ |
|---|---:|---:|
| Stays below $N$ | $N^{17/20}/128$ | $N^{17/20}/57$ |
| Stays strictly below its own start after time zero | $N^{17/20}/231$ | $N^{17/20}/103$ |

[Clock theorems](https://github.com/randogelist/attack-on-stokes/blob/ce39936a2005ec923e1915950f4aa8666c0ba6ea/attack-on-collatz/fast-shell/CollatzFastShell/main.lean) · [Count definitions](https://github.com/randogelist/attack-on-stokes/blob/ce39936a2005ec923e1915950f4aa8666c0ba6ea/attack-on-collatz/fast-shell/CollatzFastShell/Spine/Defs.lean#L31-L57) · [Finite recipe](https://github.com/randogelist/attack-on-stokes/blob/ce39936a2005ec923e1915950f4aa8666c0ba6ea/attack-on-collatz/fast-shell/CollatzFastShell/Spine/Recipe.lean) · Run 52325260965

## 5. Reciprocal summability at exponent 20

Let $T$ denote the shortcut map. The intended statement is

$$\sum_{\substack{n\ge2\\ \min_{i\ge0}T^i(n)>\lfloor(\log n)^{20}\rfloor}}\frac1n<\infty.$$

This asks for a uniform bound on the unnormalized reciprocal sums of exceptional starts. The broader convergence conjecture would require every positive start to reach 1.

**Partial compilation evidence.** The compiler log for r4 records `Spine.BXM28` built before the focused job failed in `Law`. For starts from 1 to $3\cdot2^t$, group by the pair of the number $h$ of odd shortcut inputs and the final residue modulo $3^{h+1}$. In each cell count all starts $A$ and the starts $R$ congruent to 2 modulo 3. Define $\Delta_t=\sum_{\text{cells}}(3R-A)_+$. The word-offset variation is exactly $2\Delta_t$. With $t_j=\lfloor2^j/4\rfloor$, the remaining histogram inequality is

$$2^{100010j}\Delta_{t_j}\le 2^{t_j}\quad\text{for all sufficiently large }j.$$

The r5 log records `Quota` and `OneHit` built. The overall r5 target then failed in `Law.lean` at line 34. At 17:28 CET the r6 work check was running at `6708f1ebc`. No full RS20 target pass was counted. For $r\ge18$ and $3\nmid a$, `shortCount_one` proves every scanned word has at least one middle phase. The middle interval is $[1/14,13/14]$ of the modulus. The proposed sufficient input `FixedQuota 100014` requires much more. If $Q_{r,a}(M)$ counts pair strings with fewer than $M$ middle phases, including multiplicity, the requirement is

$$4\cdot20^{100014}\,Q_{r,a}(30{,}004{,}340)
\le 4^{\lfloor9r/10\rfloor}$$

for all sufficiently large $r$, uniformly in $3\nmid a$. The first-hit theorem gives $Q_{r,a}(1)=0$. It does not imply the high-quota bound. The focused target `HistogramBound.main` takes the quota as a hypothesis. The separate downstream `CollatzReciprocal20.main` is outside that target.

[Offset identity](https://github.com/randogelist/attack-on-stokes/blob/9be7940b9693e49a15f5822ecf389ee7b5938e76/Local_bin/CollatzReciprocal20/CollatzReciprocal20/Spine/BXM28.lean) · [First hit](https://github.com/randogelist/attack-on-stokes/blob/5c358c49e214eec949311c55320c8b241284cfd8/Local_bin/CollatzReciprocal20/CollatzReciprocal20/Spine/OneHit.lean#L123-L141) · [Quota](https://github.com/randogelist/attack-on-stokes/blob/5c358c49e214eec949311c55320c8b241284cfd8/Local_bin/CollatzReciprocal20/CollatzReciprocal20/Spine/Quota.lean) · [Focused scope](https://github.com/randogelist/attack-on-stokes/blob/6708f1ebc3bb1f7f84be182c6324ee2045c356b6/Local_bin/CollatzReciprocal20/CollatzReciprocal20/HistogramBound/main.lean) · [Downstream statement](https://github.com/randogelist/attack-on-stokes/blob/6708f1ebc3bb1f7f84be182c6324ee2045c356b6/Local_bin/CollatzReciprocal20/CollatzReciprocal20/Spine/Statement.lean) · [Downstream source](https://github.com/randogelist/attack-on-stokes/blob/6708f1ebc3bb1f7f84be182c6324ee2045c356b6/Local_bin/CollatzReciprocal20/CollatzReciprocal20/main.lean)

## 6. Other routes to universal convergence

* **First return to $20\bmod27$.** For the shortcut map, convergence implies well-foundedness of the first-return relation. The converse requires capture of every bad orbit by this section. The relation has a unique return value whenever a positive return exists. [Equivalence](https://github.com/randogelist/attack-on-stokes/blob/6f2f819d2854f65d3cf5206828906d144835a60e/attack-on-collatz/frontier-super-cofinal/FrontierSuper/FirstReturnEquivalence27.lean) · [Return map](https://github.com/randogelist/attack-on-stokes/blob/6f2f819d2854f65d3cf5206828906d144835a60e/attack-on-collatz/frontier-super-cofinal/FrontierSuper/FirstReturnMap27.lean)
* **Uncovered returns.** Given a locally checked defect certificate and positive predecessor density, ordinary convergence in the equivalent shortcut formulation is equivalent to zero lower harmonic density of the saturation of the bad, uncovered support. A local rank check alone does not establish that smallness. [Theorem](https://github.com/randogelist/attack-on-stokes/blob/dbb56299afa12543dbbd7e2c939a289bfdcfb97e/attack-on-collatz/AttackOnCollatz/AHVRSupportFrontierAEquivalence27.lean) · [Separate axiom-backed wrapper](https://github.com/randogelist/attack-on-stokes/blob/212e06122219e7b0452bda0e633b9223698d31c0/attack-on-collatz/AttackOnCollatz/AHVRSupportFrontierAMazur27.lean)
* **Prime starts.** Zero lower harmonic density of failed generated prime cutoffs is equivalent to every prime reaching 1. Failure at a single cutoff persists at every larger cutoff. Passing from prime starts to all starts uses the explicit `AHVRPNTMazurPrimeSupportReceiver27` hypothesis. [Harmonic equivalence](https://github.com/randogelist/attack-on-stokes/blob/b6c88fa42efe90f03adb51158e9368ff8879304a/attack-on-collatz/AttackOnCollatz/AHVRSupportFrontierAGeneratedHarmonic27.lean)
* **Super-cofinal audit.** The audited ordinary convergence theorem takes nine explicit assumptions, including the prime cutoff, dyadic GRH and transfer assumptions, basin amplification, two renewal premises, completeness and super-cofinality. The axiom guard permits only the three standard foundations. The nine hypotheses remain arguments to the theorem. [Audit](https://github.com/randogelist/attack-on-stokes/blob/6f2f819d2854f65d3cf5206828906d144835a60e/attack-on-collatz/frontier-super-cofinal/FrontierSuper/Audit.lean) · Run 50675075257
* **Independent matrix route.** In `Collatz-Final`, successful bounded search for some bound and code is equivalent to existence of an accepted finite witness. Such a witness implies ordinary convergence. Scalar and diagonal witnesses are ruled out. The [clean build](https://github.com/randogelist/Collatz-Final/actions/runs/40174097923) and [later cached audit](https://github.com/randogelist/Collatz-Final/actions/runs/40177717656) do not provide a witness. [Search theorem](https://github.com/randogelist/Collatz-Final/blob/54c89bb7fce9680f6b60afb050cbfefa4887fb3d/RawSearch.lean#L197-L278) · [Obstruction](https://github.com/randogelist/Collatz-Final/blob/54c89bb7fce9680f6b60afb050cbfefa4887fb3d/MatrixObstruction.lean#L141-L184)

## How to read the records

The CSV links each source file at the revision reviewed. Build success refers to the requested target at that revision. A job that fails later can still contain completed dependency modules. A passing implication can have open mathematical inputs. This was a read-only review of existing evidence. No new Lean compilation, kernel replay or certification was performed.
