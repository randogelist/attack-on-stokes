# M149 and Dirichlet GRH

**Recovered construction and independent checks · 23 December 2026**

On the two-way all-zero binary tape, start in state 0. For the [recovered CSV](Dirichlet_GRH_149.csv) the [standalone Leaner 3 proof](leaner-03/Conclusion.lean) establishes

$$
\boxed{M_{149}\uparrow\quad\Longleftrightarrow\quad
\text{Dirichlet GRH including }\zeta.}
$$

There are 149 working states and one terminal label. The only halt instruction is $(145,0)\mapsto(0,R,H)$. The [original construction](Dirichlet_GRH_149.md) is dated 22 December 2026. Its [checker](Dirichlet_GRH_149.cjs) regenerated the table and reproduced the finite certificates. This package also contains a [separate C++ check](verify.cpp), an [alternative forward argument](forward/forward.md), and a strengthened converse below. The proof uses classical results on Dirichlet $L$-functions. The standalone proof uses native evaluation for the finite check. A separate application of the compact GRH theorem yields nonhalting.

## Lean scope

**[Leaner 3 checked both directions](leaner-03/README.md)** for the same CSV machine using streams of bits. In [Conclusion.lean](leaner-03/Conclusion.lean), `M149.blank_iff_grh` has no additional mathematical premises. It uses `native_decide` for the 20,041 bounded comparisons. The [dependency report](leaner-03/evidence/CheckProof.txt) separates the equivalence from `M149.blank_never_halts`, which also uses the compact Dirichlet GRH proof.

The [Leaner build record](../LEANER_MACHINE_RESULTS.md) also covers the earlier scheduler builds and the related M40 finite-input results.

### Earlier implementation on Leaner 1 and 2

The [implication from nonhalting to Dirichlet GRH](VERIFICATION.md) uses no additional hypotheses. The [reduced forward theorem](REDUCED_FORWARD.md) in this implementation requires the averaged Hadamard identity and the Perron estimates under GRH. Leaner 2 [checked both versions](https://github.com/randogelist/test/actions/runs/51405407645), including the one with native evaluation of the finite range.

[Trajectory.lean](../weakpnt/RHRedWeakPNT/M149/Trajectory.lean) connects the physical [comparator](../RHRed/GIGAGP/M149Proof/Comparison.lean) to the [diagonal search](../RHRed/GIGAGP/M149.lean). [Initial.lean](../RHRed/GIGAGP/M149Proof/Initial.lean) reduces the literal table to the complete tape at step 1,021, where the products for $(2,0)$ both equal one. It also checks the tape for $(2,2)$ at step 1,093. [Tape.lean](../RHRed/GIGAGP/M149Proof/Tape.lean) supplies the five-pass computation for every admissible pair.

The following theorems are in `GPArithmetic.M149.Trajectory`. Here `DirichletLZerosOnLine` quantifies over all Dirichlet characters of every positive modulus and all zeros in the open critical strip.

* `halt_iff_violation` proves that the binary machine halts if and only if some admissible pair violates (A) below.
* `grh_of_nonhalt` proves that blank nonhalting implies Dirichlet GRH. Equivalently, `halt_of_not_grh` proves that failure of Dirichlet GRH forces a halt.
* [`nonhalt_of_grh_reduced`](../weakpnt/RHRedWeakPNT/M149/ReducedForward.lean) uses the two analytic inputs and the Boolean premise `Check.allRows = true`. Like the reverse direction, it uses only `propext`, `Classical.choice` and `Quot.sound`.
* [`nonhalt_of_grh_reduced_native`](../weakpnt/RHRedWeakPNT/M149/ReducedForwardNative.lean) supplies the Boolean result using Lean's native evaluator. Its companion `grh_iff_nonhalt_reduced_native` gives the equivalence conditional only on the two analytic inputs, with the same trust in native evaluation.

The combined target is `+RHRedWeakPNT.M149.ReducedForwardNative:leanArts` in `rh-red/weakpnt`. The script [check-table.cjs](check-table.cjs) compares all literal Lean actions with the CSV. Run it from this directory with `node check-table.cjs` in a checkout containing the [machine module](../RHRed/GIGAGP/M149Proof/Machine.lean).

## 1. What the machine searches

Let
$$
U_q(t)=\prod_{\substack{1\le j\le t\\qj+1\text{ prime}}}(qj+1)^{t-j}.
$$
For each even diagonal $q+n=2,4,6,\dots$, it visits $q=2,\dots,q+n$ in increasing order with $n$ decreasing to zero. Write $X=U_q(2n^2)$ and $Y=U_q(n(n+q))^4$. The machine stops precisely at the first pair with $X>Y$.

The implementation argument is in §4 of the original. Three details matter for the logical direction from nonhalting.

* **Coverage.** From $(q,n)$ with $n>0$ the successor is $(q+1,n-1)$. From $(q,0)$ it is $(2,q)$. Initialization gives $(2,0)$. Every permitted pair has finitely many predecessors.
* **Progress.** Four passes multiply by $U_q(n(n+q))$ and one computes $U_q(2n^2)$ from 1. In a pass of length $T$, processing $j$ leaves exactly $T-j$ exponent units. Trial division for $P=qj+1$ stops no later than divisor $P$. The copy loops and counter transfers have finite decreasing counters. Thus a single comparison cannot consume an infinite run.
* **Strictness.** The comparator starts with the two relevant runs of lengths $X+1$ and $Y+2$. It deletes on the right first. The halt is reached exactly when $X+1\ge Y+2$, equivalently $X>Y$. Equality leaves one bit on the right, and reset proceeds.

It follows that blank nonhalting is equivalent to

$$
\tag{A} U_q(2n^2)\le U_q(n(n+q))^4
\quad(q\ge2,\ n\ge0,\ n\equiv q\bmod 2).
$$

## 2. A stronger converse

For a fixed $q\ge2$ it suffices to assume (A) for **all sufficiently large** $n$ of the indicated parity. This already rules out every zero with $1/2<\Re s<1$ of every character modulo $q$.

Set
$$
B_q(t)=\sum_{j\ge1,\ qj+1\ {\rm prime}}(t-j)_+\log(qj+1),
\qquad K_q(y)=4B_q(y/2)-B_q(y).
$$
The rescaled difference avoids a lower-end correction in the Mellin transform. For large $y$ choose the first $n\equiv q\bmod 2$ with $n\ge\sqrt{y/2}$. Then $n<\sqrt{y/2}+2$ and $0\le n(n+q)-y/2=O_q(\sqrt y)$. Monotonicity and (A) imply
$$
K_q(y)\ge-4[B_q(n(n+q))-B_q(y/2)]
          \ge-C_q y^{3/2}\log(2y),
$$
because the right slope at $u$ is at most $u\log(qu+1)$. Increase the constant on the initial compact interval. Thus $G_q(y)=K_q(y)+C_q y^{3/2}\log(2y)$ is nonnegative for $y\ge1$.

For $\Re s>1$, integrate against $y^{-s-2}dy$ from 1 to infinity. The transform of $(y-j)_+$ is $j^{-s}/(s(s+1))$ for $j\ge1$. Since $B_q$ vanishes through 1, the scaled term gives exactly
$$
\begin{aligned}
F_q(s)&=\int_1^\infty G_q(y)y^{-s-2}\,dy\\
 &=\frac{2^{1-s}-1}{s(s+1)}
   \left[\frac{q^s}{\varphi(q)}
    \sum_{\chi\bmod q}-\frac{L'}{L}(s,\chi)+E_q(s)\right]
 +C_q\left[\frac{\log2}{s-1/2}+\frac1{(s-1/2)^2}\right].
\end{aligned}
$$
Here $E_q$ is holomorphic on $\Re s>1/2$. Indeed, replacing $(p-1)^{-s}$ by $p^{-s}$ costs $O_{\mathcal K}(p^{-\Re s-1})$ before the log weight, locally uniformly on compact sets $\mathcal K$. The removed powers $p^k$ for $k\ge2$ converge absolutely in that half-plane. Character orthogonality at the residue 1 gives every logarithmic derivative the same coefficient.

The multiplier $2^{1-s}-1$ cancels the principal pole at 1. It is positive for real $1/2<s<1$ and has no zero anywhere in the open strip $1/2<\Re s<1$. Every real pole there would be simple with **negative residue**, because a zero of multiplicity $m$ contributes $-m$ to the residue of $-L'/L$.

Suppose the real convergence abscissa $\alpha$ of the integral exceeds $1/2$. Then $\alpha\le1$ and positivity forces a singularity at $\alpha$. To see this, if the continuation were regular there, expand at a nearby real $\sigma>\alpha$ in the variable $z=\sigma-s$. The Taylor coefficients are integrals of $G_q(y)y^{-\sigma-2}(\log y)^k/k!$, all nonnegative. For $\sigma$ close enough the disk reaches a real point left of $\alpha$. Monotone convergence would give convergence there. This is impossible. The putative singularity must be a pole, cannot be at 1, and its negative residue contradicts $F_q(\sigma)\ge0$ immediately to its right.

Therefore the integral is holomorphic on $\Re s>1/2$. An off-line zero on the right would produce a genuine pole, even if other characters vanished at the same point, because their multiplicities add. Primitive characters occur at their conductors, and $\zeta$ is covered via the principal character modulo 2. Finite Euler factors for induced characters have no zeros for $\Re s>0$. Reflection by the functional equation supplies the other half of the strip. This proves (A) implies Dirichlet GRH.

**Consequence.** If a primitive character of conductor $f$ has an off-line zero, every modulus $q\ge2$ divisible by $f$ has infinitely many strict reversals with $n\equiv q\bmod2$. A zero on the left first reflects to a zero for the conjugate character of the same conductor. Thus even a family such as $q=k!$ for $k\ge2$, with eventual validity for each such $q$, would suffice for the converse. This is a statement about the comparisons. The supplied machine itself stops at its first violation.

## 3. Forward direction and the finite boundary

Assume Dirichlet GRH. Sections 3.1–3.4 of the [December construction](Dirichlet_GRH_149.md) give the proof with explicit constants. If $n\le q$, then $2n^2\le n(n+q)$, so monotonicity suffices. For $n>q$ set $a=qn(n+q)$ and $b=2qn^2$. The integrated prime sum $R_q(y)=\sum_{p\equiv1\bmod q}(y-p)_+\log p$ satisfies $R_q(qt+1)=q\log U_q(t)$. The required difference is $4R_q(a+1)-R_q(b+1)$.

The original proof averages the integrated explicit formula over characters and then subtracts the contribution of higher prime powers. The shift $nq$ in $n(n+q)$ supplies room for the error. In the notation of (2) in that proof, a sufficient condition is
$$
\frac{4a^2-b^2}{2\varphi(q)(4a^{3/2}+b^{3/2})}-Z_q
\ \ge\ E(q,a)+0.555+1.575a^{-1/6}.
$$
For $q\ge100$ the left side exceeds 1.04 and the right side is below 0.79. For $2\le q<100$, the left side increases and the right side decreases with $n$. Checking $n=256$ thus suffices for $n\ge256$. The remaining $q<n\le255$ comparisons are finite. The bounds cover **both parities**.

The [second derivation](forward/forward.md) bounds the two zero sums together and uses a different finite boundary, $qn(n+q)+1<10^6$. Its [integer check](forward/finite.js) passed 10,751 pairs, 5,355 of the required parity. For the completed functions and their logarithmic derivatives see [Helfgott, Part I, §§3.5.5 and 3.7.4](https://webusers.imj-prg.fr/~harald.helfgott/anglais/PartI.pdf#page=58).

## 4. Replay and scope

The original Node.js checker reproduced all 149 rows, verified 432 specified actions on 261 partial states, and reported 1,687 terminal symbolic branches, 14 division cases, eight copying cases and 366 instruction/sign combinations. It checked the 98 analytic margins and all 20,041 bounded comparisons. Its 149-state minimum concerns only direct identifications of its fixed controller.

The independent C++17 replay reads only the CSV. It executes the first comparison from the all-zero tape and reaches $(2,0)$ at step 45 and $(2,2)$ at step 1,093. Additional **synthetic** tape checks cover 4,096 pair successors, trial division for 3 through 64, and all 16,384 comparator inputs $1\le X,Y\le128$. The 8,128 strict reversals halt. All 128 equalities reset. These bounded simulations supplement the symbolic argument.

The C++ checker independently verifies the two original bounded ranges. It uses the actual totient and directed fixed-point integer intervals at scale $10^8$. For $v\in[0,1/3]$, the positive odd-power expansion of $2\operatorname{atanh}v$ through exponent 23 has tail below one fixed-point unit. Factoring out powers of two reduces all needed logs to this case. Integer bisection encloses the roots. All 98 analytic margins were positive, the least lower endpoint being $0.02480228$ at $q=3$. The C++ product check uses natural logarithms and a separate sieve. All 20,041 comparisons were strict, including 9,996 parity-matched pairs. The smallest lower endpoint of the natural log gap over **both** parities was $404.38445081$ at $(2,3)$. This particular pair is outside the machine's parity class.

The [integer weight replay](check-weights.cjs) independently computes the sums in [Weights.lean](../RHRed/GIGAGP/M149Proof/Weights.lean). It uses the bit length of the exact eighth power of each prime and accumulates the two weighted sums with arbitrary-precision integers. All 20,041 upper bounds on the left fit under the lower bounds on the right. The smallest integer gap is 4,439 at $(2,3)$. This is a gap between integer weights, distinct from the natural log gap above.

Run these commands from this directory with Node.js 20+ and a C++17 compiler supporting signed 128-bit integers, such as GCC on Linux or WSL.

```sh
node Dirichlet_GRH_149.cjs
node check-table.cjs
node check-weights.cjs
g++ -std=c++17 -O3 -Wall -Wextra verify.cpp -o verify
./verify
node forward/finite.js
```

The standalone replays ran under the Leaner-02 account using Node.js 24.22.1 and GCC 14.2.0. They are separate from the scheduler's Lean build.
