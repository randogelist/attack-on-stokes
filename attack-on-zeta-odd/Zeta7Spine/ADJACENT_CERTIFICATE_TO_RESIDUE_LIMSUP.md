# From an adjacent Euler certificate to the original residue-limsup shape

Branch: main  
Target: B-Tier  
Date: 2026-12-06  
Evidence: paper derivation using the actual Euler family; no new Lean declaration, native request, or cofinal arithmetic supply.

## 1. Fix the exact rational phase and its residues

Use the actual rational Euler sums

\[
L_J=\frac{64}{63}\sum_{n=0}^{J-1}2^{-n-1}
\sum_{r=0}^{n}(-1)^r\binom nr(r+1)^{-7}.
\]

For integers \(k\ge0\), define

\[
x_k=k!L_{k^2}=\frac{A_k}{v_k},\qquad
A_k\in\mathbb Z,\quad v_k\in\mathbb N_{>0},\quad
\gcd(A_k,v_k)=1,
\qquad s_k=A_k\bmod v_k.
\]

Thus \(0\le s_k<v_k\). Let

\[
t_k=\left\lfloor x_k+\frac12\right\rfloor,
\qquad r_k=x_k-t_k,
\qquad c_k=t_{k+1}-(k+1)t_k.
\]

Nearest-integer rounding, including either half-integer tie, gives

\[
|r_k|=\operatorname{dist}(x_k,\mathbb Z)
=\frac{\min(s_k,v_k-s_k)}{v_k}\le\frac12.
\]

The requested statistic is therefore exactly

\[
W_k=\frac{4(k+1)\min(s_k,v_k-s_k)}{v_k}
=4(k+1)|r_k|.
\]

These \(t_k,c_k\) are the same actual rounded Euler integers and carries
used by the [existing carry construction][carry-witness].

## 2. Every nonzero carry controls the residue at that same index

Define the finite rational defect

\[
h_k=x_{k+1}-(k+1)x_k
=(k+1)!\bigl(L_{(k+1)^2}-L_{k^2}\bigr)>0.
\]

The actual Euler sums are strictly increasing. Their [positive moment
representation and enclosure][degree-analysis] give
\(0<\zeta(7)-L_J\le(64/63)2^{-J}\). Consequently

\[
0<h_k\le H_k:=\frac{64}{63}(k+1)!2^{-k^2}.
\]

Substituting \(t_k=x_k-r_k\) gives the exact identity

\[
c_k=h_k+(k+1)r_k-r_{k+1}.
\]

If the integer \(c_k\ne0\), then
\(1\le|c_k|\le h_k+(k+1)|r_k|+1/2\). Hence

\[
\boxed{c_k\ne0\quad\Longrightarrow\quad W_k\ge2-4h_k.}
\tag{L1}
\]

The decay of \(H_k\) is elementary and uniform. For \(k\ge1\),

\[
\frac{H_{k+1}}{H_k}=\frac{k+2}{2^{2k+1}}
\le2^{-k}\le\frac12,
\]

using \(k+2\le2^{k+1}\), proved by induction. Thus
\(H_k\le H_1 2^{-(k-1)}\to0\), and so \(h_k\to0\).
Moreover \(H_3=(64/63)\,24/512=1/21\); monotonicity gives the exact
finite strengthening

\[
\boxed{k\ge3,\ c_k\ne0
\quad\Longrightarrow\quad W_k\ge\frac{38}{21}>1.}
\tag{L2}
\]

This gives a residue witness at \(k\) itself, beyond the existing selector's
successful diagonal enclosure check at \(k\) or \(k+1\).

## 3. A concrete finite seed at index ten

The underlying rational input seed is \(L_{100}\), with
\(1<L_{100}<97/96\). Indeed,
\(\zeta(7)<1+1/128+\int_2^\infty t^{-7}dt=97/96\), while
\(\zeta(7)>129/128\) and
\(\zeta(7)-L_{100}\le(64/63)2^{-100}<1/128\).

The [existing carry-arithmetic source][carry-seed] contains
`roundedEuler_eleven_mod_eleven` and `eulerCarry_ten_ne_zero`.
Its [published source-bound work-check record][carry-evidence] records
the exact integer \(t_{11}=40250076\) and residue \(t_{11}\bmod11=9\).
Therefore

\[
c_{10}=t_{11}-11t_{10}\equiv9\pmod{11}.
\]

None of \(-1,0,1\) has residue nine modulo eleven, so \(|c_{10}|\ge2\).
The same triangle inequality used in (L1) now gives

\[
\boxed{
x_{10}=10!L_{100},\qquad
W_{10}\ge6-4h_{10}\ge\frac{122}{21}>1,
\qquad44\min(s_{10},v_{10}-s_{10})>v_{10}.
}
\tag{S10}
\]

The sharper exact bound is
\(W_{10}\ge6-(256/63)\,11!/2^{100}\).
An entirely explicit unreduced seed packet is

\[
\begin{aligned}
v&=63\cdot2^{100}(100!)^7,\\
A&=64\cdot10!\sum_{n=0}^{99}2^{99-n}
\sum_{r=0}^{n}(-1)^r\binom nr
\left(\frac{100!}{r+1}\right)^7,\qquad s=A\bmod v.
\end{aligned}
\tag{S10a}
\]

Every \(r+1\) divides \(100!\), so \(A\) is an integer; \(v>0\) and
\(A/v=x_{10}\). Reduction does not change lattice distance, hence
\(44\min(s,v-s)>v\) follows from (S10). These are finite definitions,
without a numerical pilot. The earlier work record concerns the exact
carry source; the new score bound is a paper deduction. This one seed
does not establish a limsup.

## 4. One adjacent certificate gives a bounded finite witness search

Fix \(N\ge3\) and suppose an actual adjacent certificate is supplied at
\(B=N!\). Write

\[
\rho_0=\rho_{J,m},\quad\rho_1=\rho_{J+1,m},\quad
\rho_2=\rho_{J+2,m},\quad q=\operatorname{den}(\rho_1),
\quad\delta=\rho_1-\rho_0,
\qquad Bq\delta<1.
\]

The [pinned finite-transport proof, sections 6–7][cross-inference] constructs

\[
\eta=\min\left\{\rho_2-\rho_1,\frac1{Bq}-\delta\right\}>0
\]

and proves \(|\zeta(7)-a/b|\ge\eta\) for every reduced rational with
\(1\le b\le B\). Choose

\[
K=\max\left\{N+1,\left\lceil\frac3{4\eta}\right\rceil\right\}.
\]

Then \(4K!\eta\ge3\), since \(K!\ge K\). Some \(c_k\ne0\) must
occur for \(N\le k<K\). Indeed, if all those carries vanished, induction
would give \(t_K/K!=t_N/N!\), a rational of denominator at most \(N!\).
But the [actual rounded-error estimate][carry-equivalence] gives

\[
\left|\zeta(7)-\frac{t_K}{K!}\right|
<\frac3{4K!}\le\eta,
\]

contradicting that rational separation. A finite exact scan therefore finds
a nonzero carry in this explicit interval. Equation (L2) supplies

\[
\boxed{4(k+1)\min(s_k,v_k-s_k)>v_k.}
\tag{L3}
\]

All data in this finite search are rational or integer. Its soundness uses
the established analytic enclosure, without numerical evaluation of zeta.

## 5. Cofinal supplied certificates imply a strict limsup

Assume the arithmetic input

\[
\forall N\ge3\ \exists J,m:
\operatorname{AdjacentCheck}(N!,J,m).
\tag{L4}
\]

Section 4 gives nonzero carries at arbitrarily large \(k\). Given
\(\epsilon>0\), choose the starting index large enough that
\(4h_k\le\epsilon\) throughout its tail. Equation (L1) then supplies
arbitrarily late \(W_k\ge2-\epsilon\). Thus, with the extended-real limsup,

\[
\boxed{\limsup_{k\to\infty}
\frac{4(k+1)\min(s_k,v_k-s_k)}{v_k}\ge2>1.}
\tag{L5}
\]

One finite certificate proves (L3), not (L4) or (L5). No new cofinal supply
is constructed here. If the user's earlier \(s_k,v_k\) arise from another
rational phase \(y_k\), an identification or a proved transfer
\((k+1)|\operatorname{dist}(y_k,\mathbb Z)-
\operatorname{dist}(x_k,\mathbb Z)|\to0\) is required. The stronger bound
\((k+1)|y_k-x_k|\to0\) suffices by the lattice-distance Lipschitz inequality.
The common probability representation alone supplies neither transfer.

An independent read-only review checked the exact phase and integer packet,
the near-one interval, every carry/score constant, the finite window, and
the conditional limsup quantifiers. No substantive defect was found.
The companion [RESIDUE_SEED_10_CERTIFICATE.json](RESIDUE_SEED_10_CERTIFICATE.json)
records the finite certificate and its evidence scope.

## Sources and evidence scope

The Euler transport links and published receipt are fixed at
`53199140f5c9db2f8189b155076d120b2cbd58f0`; the exact finite-seed source is
`ea4fe039258c43e48b7b57c83ca1645e03571297`. The receipt records exit-zero
work checks on workers 07 and 08 for that earlier carry target, without a
theorem-axiom audit. The new deductions (L1)–(L5) and (S10) are paper
results; the limsup deduction retains the explicit cofinal input (L4). They carry no new
native pass, final certification, database admission, or unconditional
irrationality claim.

[degree-analysis]: https://github.com/randogelist/attack-on-stokes/blob/53199140f5c9db2f8189b155076d120b2cbd58f0/attack-on-zeta/calibration/ZETA7_EULER_DEGREE_ESCAPE_ANALYSIS.md
[cross-inference]: https://github.com/randogelist/attack-on-stokes/blob/53199140f5c9db2f8189b155076d120b2cbd58f0/attack-on-zeta/calibration/ZETA7_EULER_CROSS_INFERENCE.md
[carry-witness]: https://github.com/randogelist/attack-on-stokes/blob/53199140f5c9db2f8189b155076d120b2cbd58f0/attack-on-zeta/OddZetaConditional/Zeta7CarryWitness.lean
[carry-equivalence]: https://github.com/randogelist/attack-on-stokes/blob/53199140f5c9db2f8189b155076d120b2cbd58f0/attack-on-zeta/OddZetaConditional/Zeta7CarryEquivalence.lean
[carry-seed]: https://github.com/randogelist/attack-on-stokes/blob/ea4fe039258c43e48b7b57c83ca1645e03571297/attack-on-zeta/OddZetaConditional/Zeta7CarryArithmetic.lean
[carry-evidence]: https://github.com/randogelist/attack-on-stokes/blob/53199140f5c9db2f8189b155076d120b2cbd58f0/attack-on-zeta/calibration/ZETA7_RESIDUE_NATIVE_WORK_CHECKS.json
