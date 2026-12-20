# WX-06 / WX-I06 · A one-sided test on prime prefixes

**PreLean pass 5, BX-42.** [The source target](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX06PrefixCheck.lean) passed the [Worker 2 check](URH_WX_NATIVE.md) via `URHWXExtensionCheck` at `32785d4522`. The implication is conditional on the original sampled identity and a bound for every residual datum. The seven selected suppliers remain open.

## 1. What the arithmetic argument has to give

Fix the actual package $P$, the index set $I$ and $d\in\mathrm{residualImage}(S,I)$. Write $v_k=S.\mathrm{vonMangoldt}(d,k)$. Choose the same $M$ in the two tests below, with $M_0=M_1=0$. For $N\ge 2$ set

$$
E_n=\sum_{2\le k\le n}v_k-M_n,\qquad
T_N=\frac1N\sum_{1\le n<N}\Re E_n.
$$

1. Give `MellinMatch` for the actual regularization $F=P.\mathrm{continuation.regularized}(d)$ and this $E$. The existing `ResidualProbes.of_center` accepts `EulerCenter` and `SampleCorrection` for the same samples.
2. Prove one of the following bounds for every $\varepsilon>0$. Constants and cutoffs can depend on the datum and on $\varepsilon$.

| Test | Required inequality or series | Energy conclusion in Lean |
| --- | --- | --- |
| `Lower` | $T_N\ge -C_\varepsilon N^{1/2+\varepsilon}$ for all sufficiently large $N$ | `ResidualProbes.lower_estimate` |
| `WeightedLower` | $\sum_{N\ge 2}\max(-T_N,0)N^{-3/2-\varepsilon}<\infty$ | `ResidualProbes.weighted_estimate` |

Both conclusions are `ImageEstimate S I`. The pointwise version has exactly the type in [(65.2)](URH_CONDITIONAL_CLOSURE_B-TIER.txt). To work directly with the prime coefficients, apply `lower_centered_iff`. Its finite identity is

$$
T_N=\sum_{2\le k<N}(1-k/N)\Re v_k-\frac1N\sum_{0\le n<N}\Re M_n .
$$

Each $k$ occurs in $N-k$ prefixes. The formal sums at $N=0,1$ are zero under Lean's division convention. A bound on a sparse subsequence alone does not meet either test. A single even reading from [pass 4](URH_WX06_EVEN_PRELEAN.md) gives `Lower` by `ResidualProbes.lower_of_even`. Its character-span version keeps `cx` explicit in `ResidualProbes.lower_of_span`. Neither the general lower test nor the weighted test needs a reconstruction hypothesis.

## 2. Why the sign is enough

The argument uses discrete Abel summation in place of the integral in (65.4). Put $t=s+1$, $w(t)=(t-4)/(t+1)$ and $F^\#(w)=\overline{F(\bar w)}$. The product $H=(F F^\#)\circ w$ is analytic on $\Re t>3/2$, and $H(4)\ne0$.

**Start at the germ.** If the homogeneous equation $F'=FA$ holds frequently at the punctured center, analytic uniqueness and the original disk ODE finish the proof. Otherwise, near that center the sampled series must be summable, since a nonsummable L-series has totalized value zero. Approach $4$ from the left to get some $3/2<x<4$ with absolute summability at $x$. This split avoids a hidden growth assumption on $M$.

**Separate the signs.** Let $U_n=2(n+1)T_{n+1}$, $p_n=\max(U_n,0)$ and $q_n=\max(-U_n,0)$. Both vanish at zero. Each of the two tests implies $\sigma(q)\le5/2$, with $\sigma$ denoting the abscissa of absolute convergence. The initial bound

$$
|U_n|\le 2n^x\sum_{k\ge1}|E_k|k^{-x}
$$

gives $\sigma(p)\le x+1<5$. For $K_u(t)=\sum_{n\ge1}u_n(n^{-t}-(n+1)^{-t})$, the exact finite Abel formula leaves the single boundary term $U_N N^{-t}$. This tends to zero for $\Re t>x$, giving $L(2\Re E,t)=K_p(t)-K_q(t)$ there.

**Continue the product equation.** With $A$ the sampled holomorphic correction, the germ becomes

$$
H'=H\bigl(G-(t-1)K_p\bigr),\qquad
G=((A+A^\#)\circ w)w'+(t-1)K_q .
$$

The first difference gains a power, so $G$ is analytic throughout $\Re t>3/2$. Suppose $\sigma(p)=b+1>5/2$. Then $3/2<b<4$. The identity theorem gives the equation on $\Re t>b$. At a real zero of order $m>0$ at $b$, write $H(t)=(t-b)^m g(t)$ with $g(b)\ne0$. For real $x>b$ close to $b$, positivity of $K_p(x)$ implies

$$
0<m\le (x-b)\Re\bigl(G(x)-g'(x)/g(x)\bigr)\longrightarrow0.
$$

Thus $H(b)\ne0$. The negative sign in the product equation is essential here.

**Exclude the boundary.** Subtract the first Taylor term of the kernel. Two mean-value bounds give

$$
|n^{-t}-(n+1)^{-t}-t n^{-t-1}|
\le |t|\,|t+1| n^{-\Re t-2}.
$$

Consequently $J_p=K_p-tL(p,t+1)$ on the common domain has an analytic continuation to a neighborhood of $b$ by summing the remainder. There the function

$$
\frac{G-H'/H-(t-1)J_p}{(t-1)t}
$$

continues $L(p,t+1)$ through the real abscissa. The local Landau argument rules this out. After removing any finite head, alternating derivatives to the right give a nonnegative Taylor value at one fixed real point to the left. All partial sums are bounded there, contradicting the abscissa.

This proves $\sigma(p)\le5/2$ on paper. The analytic product equation now holds on the full half-plane. Its nonzero value at $4$ excludes every zero there. Returning to the disk gives the nonvanishing needed by `sparseEnergy_iff_disk_nonzero`.

## 3. Where the conditional result enters URH

| Desired output | Declaration | Further data |
| --- | --- | --- |
| The existing radius field | `GrandImage.of_lower` or `GrandImage.of_weighted` | Selected right-zero transfer into this same model |
| Exact h6 at every selected Grand object | `selected_grand_sparse_of_lower` or `selected_grand_sparse_of_weighted` | Transfer and WX-04 readouts |
| Shared conditional URH | `selected_urh_of_lower` | Transfer, downward providers, Grand reflection and motivic order cases |
| Joint root with concrete provider inputs | `selected_urh_of_prefix_data` | Transfer, PLSI adapter, gamma lifts, Euler realization, finite Hecke supply and motivic order cases |

The readout conclusion is $\forall g\,\forall J\,\exists j\ge J,\ b_g(j)(f_g(j)-a_g(j))\le1$. The proof uses the existing `GrandImage.budget`. The joint route uses `selected_urh_shared_of_order_cases`. Neither application constructs the selected transfer or verifies the residual bounds. A native check would verify the conditional reductions and leave those explicit inputs visible in the types.

[Source order and evidence](URH_WX06_PRELEAN_PREFIX.txt) · [Task](URH_WX_TASKS/WX-06_Grand_Sparse_Bound.txt)
