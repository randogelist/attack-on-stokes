# A real Cauchy sequence from a hypothetical off-line zero

**Discussion · WX01 · 27 December 2026 · main**

With the compact arithmetic estimate and quadratic-twist selection in the project's AHVRPNT dependencies, the contrapositive has a concrete witness. Bisect the set of real exponents where a positive Laplace integral diverges. The lower endpoints $u_n$ satisfy
$$
m\ge n\quad\Longrightarrow\quad 0\le u_m-u_n\le 2^{1-n}.
$$
If a zero exists to the right of the critical line, no real number can be their limit. Applying sequential completeness gives the requested implication
$$
\boxed{\mathrm{CX\_COMPLETENESS\_R}\ \Longrightarrow\ \mathrm{RH}.}
$$

This is an on-paper adaptation of the project's one-sided Landau argument. The key arithmetic estimate is a substantial imported lemma. Absolute convergence of AHVRPNT moments alone does not supply it. The derivation avoids the project's final RH and GRH theorems. The new Lean source is uncompiled. No independent certification of the imported arithmetic is claimed.

## 1. The sequence

For a positive measure $\mu$ on $[0,\infty)$ and a number $\beta>0$ put
$$
I(x)=\int_0^\infty e^{-xv}\,d\mu(v),\qquad
D=\{\beta\}\cup\{x\in\mathbb R:I(x)=+\infty\}.
$$
Assume $I(x)<\infty$ for every $x>2+\beta$. Begin with $[u_0,v_0]=[\beta,2+\beta]$. At stage $n$ put $m=(u_n+v_n)/2$.

- If $m$ is an upper bound of $D$, take $[u_{n+1},v_{n+1}]=[u_n,m]$.
- Otherwise take $[u_{n+1},v_{n+1}]=[m,v_n]$.

This classical definition does not require an algorithm for deciding convergence. Every $v_n$ is an upper bound of $D$, and every $u_n$ lies below every upper bound of $D$. Both assertions hold initially and are preserved by the two cases. The interval length is $2^{1-n}$, proving the Cauchy estimate without first choosing a supremum.

**Where completeness enters.** If the lower endpoints have real limit $L$, the upper endpoints have the same limit and the two inequalities give $L=\sup D$. In particular $L\ge\beta$, and $I(x)<\infty$ for all $x>L$. Below we exclude every such $L$ under the zero hypothesis. Completeness is also part of the ambient real and complex analysis in the imported libraries.

## 2. Arithmetic data from the package

Suppose $\rho=\sigma+i\tau$ is a zeta zero with $1/2<\sigma<1$. Reflection and classical nonvanishing for $\Re s\ge1$ reduce failure of RH to this case. Set
$$
M=18480,\quad a=9239,\quad
\epsilon=(\sigma-1/2)/64,\qquad
\beta=1/2+8\epsilon.
$$
Then $0<\epsilon<1/100$ and $1/2<\beta<\sigma$. Since $a^2\equiv1\bmod M$ and $a\equiv7\bmod8$, the auxiliary-prime class meets the project's hypotheses.

The project's quadratic-twist selection lemma at height $|\tau|$ gives a prime $d\equiv a\bmod M$ such that for every character $\chi\bmod M$, the twist $\chi\eta_d$ by $\eta_d(n)=(n/d)$ has no zero in
$$
\Re s\ge\beta,\qquad |\Im s|\le|\tau|.
$$
This selection concerns a finite height range.

Let $\widetilde L_\chi$ be the Dirichlet $L$-function with the pole removed by multiplication by $s-1$ when principal. Write $q_\chi=\widetilde L_\chi'/\widetilde L_\chi$, and put
$$
J(s)=\frac{\sum_{\chi\bmod M}\big(q_{\chi\eta_d}(s)-q_\chi(s)\big)-1}{\varphi(M)},\qquad
\lambda(n)=\mathbf1_{n\equiv1\bmod M}\Lambda(n)(1-\eta_d(n)).
$$
The project's real prime error at $e^v$ is
$$
E(v)=\sum_{n\le e^v}\lambda(n)(1/n-e^{-v})
       -\frac v{\varphi(M)}-\Re J(1).
$$
It is locally integrable and $|E(v)|\le Ce^v$ for $v\ge0$, by $0\le\lambda(n)\le2n$.

**The essential arithmetic input** is the following estimate in the compact source for the selected $d$ and $\epsilon$.
$$
\tag{P} E(v)\le e^{(\beta-1)v}\qquad(v\ge V).
$$
The threshold $V$ may depend on $d$ and $\epsilon$. The source derives this from its covolume bounds, existence of admissible data, and a second-scale window estimate. This is the arithmetic dependency of the existing fixed-modulus RH reduction. Here it is used as an imported lemma.

## 3. The pole and its sign

The Laplace transform
$$
\Phi(s)=\int_0^\infty E(v)e^{(1-s)v}\,dv
       =\frac{J(s)/s-\Re J(1)}{s-1}\qquad(\Re s>2)
$$
continues meromorphically. Indeed the Euler logarithmic derivative and character orthogonality give
$$
\sum_n\lambda(n)n^{-s}=J(s)+\frac{s}{\varphi(M)(s-1)} .
$$
Each term with weight $1/n-e^{-v}$ on $v\ge\log n$ contributes $n^{-s}/(s(s-1))$ before multiplication by $\lambda(n)$. The extra double pole cancels the transform of $v/\varphi(M)$. Conjugate characters show $J(1)$ is real, so $s=1$ is removable. These logarithmic derivatives use the same twisted von Mangoldt coefficients as AHVRPNT.

In $0<\Re w<1$ all poles are at most simple and
$$
\operatorname{Res}_{s=w}\Phi(s)
=\frac{\sum_{\chi\bmod M}\big(
\operatorname{ord}_w\widetilde L_\chi-
\operatorname{ord}_w\widetilde L_{\chi\eta_d}\big)}
{\varphi(M)\,w(1-w)} .
$$

- At $w=\rho$ the principal untwisted factor vanishes, by the imprimitive Euler factor identity for $\zeta$. All twisted orders vanish. Thus $\Phi$ has a genuine pole at $\rho$.
- For real $\beta<w<1$ all twisted orders also vanish. The denominator is positive, so each actual real pole has **positive residue**. There are no poles for real $w\ge1$.

The order bound matters. A sign on the residue alone would give insufficient information at a higher-order pole.

## 4. Why the witness cannot have a real limit under the zero hypothesis

Take $V\ge0$ in (P), $K=\max(1,Ce^{2V})$, and
$$
\boxed{d\mu(v)=\big(K e^{\beta v}-e^vE(v)\big)\,dv,\qquad v\ge0 .}
$$
This measure is positive. For $v\ge V$ this follows from (P), and on $[0,V]$ it follows from the crude growth bound. Its transform is finite for $\Re s>2$, where
$$
B(s)=\int_0^\infty e^{-sv}\,d\mu(v)=\frac K{s-\beta}-\Phi(s).
$$
Use this $\mu$ and $\beta$ in Section 1. Suppose the Cauchy sequence has a real limit $L$. Two cases exhaust the possibilities.

**Case 1. $L<\sigma$.** The integral for $B$ is holomorphic on $\Re s>L$. Indeed a slightly smaller real exponent still above $L$ dominates every fixed local derivative. Meromorphic uniqueness identifies it with $K/(s-\beta)-\Phi(s)$ there. The latter has a pole at $\rho$, a contradiction.

**Case 2. $L\ge\sigma$.** Now $L>\beta$. If $\Phi$ has a pole at $L$, its residue is positive. Then $B(x)\to-\infty$ as $x\downarrow L$, impossible for a positive measure. Hence $B$ extends holomorphically to a disk $|s-L|<\delta$.

Choose $0<h<\min(L-\beta,\delta/3)$ and put $c=L+h$. The Taylor series about $c$ converges at $L-h$, since $2h<\delta-h$. All terms in this leftward expansion are nonnegative. Differentiation for $\Re s>L$ and monotone summation give
$$
\begin{aligned}
B_{\mathrm{ext}}(L-h)
&=\sum_{k\ge0}\frac{(2h)^k}{k!}\int_0^\infty v^k e^{-cv}\,d\mu(v)\\
&=\int_0^\infty e^{-(L-h)v}\,d\mu(v)=I(L-h)<\infty .
\end{aligned}
$$
Here $B_{\mathrm{ext}}$ means the analytic continuation. The equality proves convergence of the original integral at this new point. It follows that $I(x)$ is finite for all $x\ge L-h$. Since $\beta<L-h$, this makes $L-h$ an upper bound of $D$, contradicting $L=\sup D$.

Consequently the zero hypothesis together with the cited arithmetic inputs yields a real Cauchy sequence with no real limit. Sequential completeness rules this out. This is a counterfactual construction, so it provides no actual counterexample to completeness.

## 5. How much arithmetic is necessary for this argument?

The pointwise estimate (P) can be replaced in the paper proof by a single integrated estimate. Write $E^\pm=\max(\pm E,0)$. It suffices to have some $\alpha\in(\beta,\sigma)$ such that
$$
\tag{W} \int_0^\infty E^+(v)e^{(1-\alpha)v}\,dv<\infty .
$$
Use $d\mu=e^v E^-(v)\,dv$ and use $\alpha$ in place of the floor $\beta$ in the bisection. The transform is $B=P_+-\Phi$, where $P_+$ is the transform of $E^+$, holomorphic for $\Re s>\alpha$. The same two cases apply. This proof uses only the sign of real residues at and above $\sigma$.

In particular, without (P), a hypothetical zero forces the integral in (W) to diverge for **every** $\beta<\alpha<\sigma$ for the selected twist. Estimate (P) gives convergence immediately by comparison with $e^{-(\alpha-\beta)v}$ on the tail. This separates the arithmetic obstruction from the role of completeness.

## 6. Source and evidence

The prepared Lean version uses (P) and the measure in Section 4. The weaker variant (W) is on paper only. The bisection replaces the least-upper-bound call in the compact proof of Landau's lemma. The output proposition has sequential completeness as its sole explicit premise. The proof still depends on the compact arithmetic and analytic libraries.

- [Prime error and polar identity](https://github.com/randogelist/attack-on-stokes/blob/dd9defb7309f77e13f9002b906707cc4a5ddb317/LeanCutout/Library/AHVR-4330-v6/file_0000000074588243b694003a9dc7fac8-v1/dependencies/compact-4330/project/src/New/Endgame/PrimeError.lean#L23-L78) give the exact statistic and the orders in the residue formula.
- [Quadratic-twist selection](https://github.com/randogelist/attack-on-stokes/blob/dd9defb7309f77e13f9002b906707cc4a5ddb317/LeanCutout/Library/AHVR-4330-v6/file_0000000074588243b694003a9dc7fac8-v1/dependencies/compact-4330/project/src/Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean#L189-L204) supplies the simultaneous nonvanishing needed for the signs.
- [One-sided arithmetic estimate](https://github.com/randogelist/attack-on-stokes/blob/dd9defb7309f77e13f9002b906707cc4a5ddb317/LeanCutout/CompilePackets/RemoteAHVR/upstream/RHNative/CompactPrimeError.lean#L17-L65) and its [compact origin](https://github.com/randogelist/attack-on-stokes/blob/dd9defb7309f77e13f9002b906707cc4a5ddb317/LeanCutout/Library/AHVR-4330-v6/file_0000000074588243b694003a9dc7fac8-v1/dependencies/compact-4330/project/src/New/Main.lean#L117-L167) supply (P) before the final general zero-free theorem.
- [Landau's lemma](https://github.com/randogelist/attack-on-stokes/blob/dd9defb7309f77e13f9002b906707cc4a5ddb317/LeanCutout/Library/AHVR-4330-v6/file_0000000074588243b694003a9dc7fac8-v1/dependencies/compact-4330/project/src/Lib/Analytic/Landau/PolarLandau.lean#L84-L154) is the original analytic argument. [Fixed modulus](https://github.com/randogelist/attack-on-stokes/blob/dd9defb7309f77e13f9002b906707cc4a5ddb317/LeanCutout/CompilePackets/RemoteAHVR/upstream/RHNative/FromCompactArithmetic.lean#L10-L55) gives the specialization to the ordinary zeta function.
- [The project's native comparison](https://github.com/randogelist/attack-on-stokes/blob/dd9defb7309f77e13f9002b906707cc4a5ddb317/rh-red/README.md) records work on earlier routes at [revision f69695f1dd](https://github.com/randogelist/attack-on-stokes/tree/f69695f1ddb77f9ebf18c1a96d356a485b5d1889/rh-red). I compared the source text of the four principal inputs above, the one-sided criterion and the fixed-bound wrapper with that revision. Those six files matched. Historical evidence does not verify this new Lean candidate or certify the entire imported proof independently.
