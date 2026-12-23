# Why the even samples suffice for M40

[BA-089](../ba089/README.md) · [Lean proof](../ba089/BA089/Main.lean) · [Leaner 1 job](https://github.com/randogelist/test/actions/runs/51427380090/job/158911278104) · [Rational checks](check-bridges.py)

The [paper proof](GRH-RR-M40-B-Tier.md) reconstructs the integrated prime sum using ordinary moments. The checked proof needs only the even real arguments of the [primitive RR expansion](UniversalRR-to-M40.md). The first sample gives the mass. All the others give the odd moments, which determine a continuous function on the unit interval.

## 1. Three steps in the Lean proof

| Statement | Proof | Role |
|---|---|---|
| `LevelSamples` | [`level_samples`](../ba089/BA089/Samples.lean) | Match the multiplicity-weighted zero sum at every even integer $s\ge2$ to the conductor and gamma terms minus the prime series. |
| `CompactMatch` | [`matching_profiles`](../ba089/BA089/Main.lean) | Establish continuity and equality of the odd moments on $[0,1]$. |
| `Bounds` | [`fixed_bounds`](../weakpnt/RHRedWeakPNT/M40/Bounds.lean) | Bound the coefficients and the remainder with a single choice of $k,b$ for all $y\ge8$ at each modulus. |

The $s=2$ sample already gives [HadamardIdentity](https://github.com/randogelist/attack-on-stokes/blob/48fc651fb9f04834ef78c4c58226af1e595ed817/rh-red/weakpnt/RHRedWeakPNT/M149/ZeroFormula.lean#L98-L102). The other two proofs, with moment uniqueness, give [PerronEstimates.shift](https://github.com/randogelist/attack-on-stokes/blob/48fc651fb9f04834ef78c4c58226af1e595ed817/rh-red/weakpnt/RHRedWeakPNT/M149/ZeroFormula.lean#L386-L391). The word “Perron” names the target estimate. This route uses integrals only on $[0,1]$.

## 2. Level samples with the actual zeros

Let $q\ge2$, $d=\varphi(q)$ and $D=\sum_{\chi\bmod q}\log f_\chi$ for the conductors $f_\chi$. Set $o=0$ at $q=2$ and $o=d/2$ otherwise, $e=d-o$. Write $g_q$ for [gammaMean](https://github.com/randogelist/attack-on-stokes/blob/48fc651fb9f04834ef78c4c58226af1e595ed817/rh-red/weakpnt/RHRedWeakPNT/M149/ZeroFormula.lean#L81-L100) and put
$$
 J=3+D-dg_q,\quad c_m=\Lambda(m)\sum_{\chi\bmod q}\Re\chi^*(m),
 \qquad F_s=\sum_{m\ge2}\frac{c_m}{m^s}.
$$
For $s=2r+2$, $r\in\mathbb N$, the required finite expression is
$$
 H_s=\frac J2+\frac1s+\frac1{s-1}-\frac32+
 \sum_{i=0}^{r-1}\left(\frac e{2i+2}+\frac o{2i+3}\right).
$$
The sum is empty at $r=0$. Let $z=(\chi,\rho_z)$ range over [StripZero](https://github.com/randogelist/attack-on-stokes/blob/48fc651fb9f04834ef78c4c58226af1e595ed817/rh-red/weakpnt/RHRedWeakPNT/M149/ZeroFormula.lean#L27-L45) with $m_z$ its analytic multiplicity. The first identity includes convergence.
$$
 \boxed{\quad\sum_z m_z\Re\frac1{s-\rho_z}=H_s-F_s\quad(s=2,4,6,\ldots).\quad}
$$
In Lean, `HasSum` records both facts. The project defines the kernel at two with a factor of two. Multiply the first sample by two and use [slope_expansion](https://github.com/randogelist/attack-on-stokes/blob/6fce3a46fd4164ecfaf5040c2032d6c481ac6df3/rh-red/weakpnt/RHRedWeakPNT/M149/EulerSlope.lean#L72-L98) summed over the primitive inducers, so $F_2=-\operatorname{primitiveSlope}(q)$. This gives exactly
$$
 W=J-2F_2=J+2\operatorname{primitiveSlope}(q).
$$

### How the sample identity is proved

1. [Zeros.lean](../ba089/BA089/Zeros.lean) uses [full_expansion](https://github.com/randogelist/attack-on-stokes/blob/8852ae32e986c46d6ca8613c31f433f2164ef37f/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/UNIVERSAL_RIEMANN_REBIRTH_RESOLVENT/Spine/Dirichlet.lean#L60-L62) at $a=s-1/2$. GRH places the actual strip zeros on the critical line. This uses the full expansion directly, without deriving a separate vanishing defect at each sample.
2. Build the equivalence of zero types by sending $(\chi,z)$ for a centered root of the primitive inducer to $(\chi,1/2+z)$. Use [strip_iff](https://github.com/randogelist/attack-on-stokes/blob/b4d8b4b8490fde2de7aadf0ca230e741a0f8fbe6/The_end_of_rh/TheEndOfRH/LiteratureRH/Descent/DirichletAllLevels.lean#L27-L44) and the [zero-twist equivalence](https://github.com/randogelist/attack-on-stokes/blob/8852ae32e986c46d6ca8613c31f433f2164ef37f/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXHeckeTwist.lean#L110-L120). Preserve orders with [DirichletPrimitiveOrders.order](https://github.com/randogelist/attack-on-stokes/blob/b4d8b4b8490fde2de7aadf0ca230e741a0f8fbe6/The_end_of_rh/TheEndOfRH/LiteratureRH/Descent/DirichletPrimitiveOrders.lean#L31-L53), [AHVRPNTOrders.primitive](https://github.com/randogelist/attack-on-stokes/blob/63987f688f6ec3f4a23125f799b13af56a1c05d5/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/AHVRPNTOrders.lean#L14-L26) and [Primitive.normalization](https://github.com/randogelist/attack-on-stokes/blob/8852ae32e986c46d6ca8613c31f433f2164ef37f/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandPrimitive.lean#L26-L32). The remaining equalities concern the nonzero constant $1/\Xi(3)$ and [translation by $1/2$](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Analytic/Order.lean#L573-L580). Transfer countability and the nonnegative sums along this same equivalence. Coincident ordinates from different characters remain distinct.
3. Pair [full_eq_xi](https://github.com/randogelist/attack-on-stokes/blob/8852ae32e986c46d6ca8613c31f433f2164ef37f/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/UNIVERSAL_RIEMANN_REBIRTH_RESOLVENT/Spine/Dirichlet.lean#L41-L44) with the [Euler response](https://github.com/randogelist/attack-on-stokes/blob/fbcab0f830410ea0c29f02f5e8b017e46ba92f0a/attack-on-zeta/ZETA7_GDMRH_CONDITIONAL/Spine/PrimitiveEulerResponse.lean#L186-L198) and take real parts. Sum over the characters without division by $d$. Prove that exactly the principal character has conductor one, and that the even/odd counts are $e,o$ by orthogonality at $-1$ with $q=2$ handled separately. Retain both $1/s$ and $1/(s-1)$.
4. Evaluate the gamma contribution at two using [digamma at one and one half](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/SpecialFunctions/Gamma/Digamma.lean#L47-L58). For each step $s\mapsto s+2$, the gamma terms increase by $e/s+o/(s+1)$. The [gamma recurrence](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Recurrence.lean#L24-L43) gives the same increment. Summation gives the finite $H_s$ above. [Arithmetic.lean](../ba089/BA089/Arithmetic.lean) proves the real prime series conversion in `primeSeries_hasSum` and combines the terms in `sum_response`.

## 3. Why the even samples suffice

Write $M_n(f)=\int_0^1 x^n f(x)\,dx$. The checked [single-wave moment](https://github.com/randogelist/attack-on-stokes/blob/35cc1d4f4ae841b322d6daa99b43bb48c48d075b/rh-red/weakpnt/RHRedWeakPNT/M40/Resolvent.lean#L79-L109) uses $s=n+3$. For odd $n=2a+1$, this is $s=2a+4$. For every continuous $f$ on $[0,1]$, substituting $t=x^2$ gives
$$
 M_a(f\circ\sqrt{\cdot})=2M_{2a+1}(f).
$$
If the odd moments agree, apply [moment_unique](https://github.com/randogelist/attack-on-stokes/blob/35cc1d4f4ae841b322d6daa99b43bb48c48d075b/rh-red/weakpnt/RHRedWeakPNT/M40/Moments.lean#L56-L62) to the functions composed with square root, then evaluate at $t=x^2$. No division by $x$ occurs, so the endpoint $x=0$ is included. See the [substitution lemma](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/IntervalIntegral/IntegrationByParts.lean#L536-L543).

Keep the multiplicity on each strip zero. For any countable family of continuous functions bounded in absolute value by a summable family of constants, continuity of the sum follows from uniform convergence. The [dominated integral lemma](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/DominatedConvergence.lean#L203-L215) exchanges each moment with the sum, since $x^n\le1$. The lemma [`profile_sum`](../weakpnt/RHRedWeakPNT/M40/Exchange.lean) serves all three profiles. It avoids both enumerating repeated ordinates and proving infinitude of the spectrum.

## 4. The compact profiles

Use $x\in[0,1]$ and $s=n+3$ for odd $n$. Define all three functions below to be zero at $x=0$. Set $t_z=\Im\rho_z$ and $p_s(t)=(s-1/2)/((s-1/2)^2+t^2)$.
$$
 u=\sum_z m_z p_1(t_z),\quad
 k=1-e,\quad b=u+J/2-5/2-o,\quad B_*=(J+W)/2-3+e.
$$
Here $u$ is only a spectral sum, controlled by $p_1\le3p_2$. The RR theorem is never applied at $s=1$.

### Prime contribution

The [compact prime sum](../weakpnt/RHRedWeakPNT/M40/Prime.lean) is a series of continuous functions.
$$
 A(x)=x^3\operatorname{primitiveTotal}(q,1/x)
 =\sum_{m\ge2} c_m x^2(1-mx)_+,\qquad
 M_n(A)=\frac{F_s}{s(s+1)}.
$$
Prove the cutoff equality including $mx=1$, then integrate each term up to $1/m$. The [coefficient positivity theorem](https://github.com/randogelist/attack-on-stokes/blob/6fce3a46fd4164ecfaf5040c2032d6c481ac6df3/rh-red/weakpnt/RHRedWeakPNT/M149/EulerSlope.lean#L54-L71) and the sum at two give the summable bound $c_m/m^2$.

### Spectral contribution

The [checked wave estimates](https://github.com/randogelist/attack-on-stokes/blob/35cc1d4f4ae841b322d6daa99b43bb48c48d075b/rh-red/weakpnt/RHRedWeakPNT/M40/Resolvent.lean#L61-L80) and the mass identity give the summable bound $2m_z p_2(t_z)$. Write $K_t$ for the project’s wave. Prove the positive-real complex-power identity at $x>0$ to identify
$$
 Z(x)=x^3\sum_z\operatorname{zeroTerm}(1/x,z)=\sum_z m_z K_{t_z}(x).
$$
Then the single-wave moment, summed with these weights, gives
$$
 M_n(Z)=\frac{H_s-F_s}{s(s+1)}+\frac u s-\frac{W/2}{s+1}.
$$
The checked sequence theorem uses ordinates indexed by $\mathbb N$. [Spectral.lean](../weakpnt/RHRedWeakPNT/M40/Spectral.lean) instead sums over the countable family of character-labelled zeros.

### Elementary contribution

Write $\beta_j=e$ for even $j$ and $\beta_j=o$ for odd $j$. Group each constant with its own power of $x$ and use
$$
 \begin{aligned}
 E(x)&=x/2+x^2[b-k(1+\log x)]+x^3[o(1-\log x)-B_*]\\
 &\quad+\sum_{j\ge2}\beta_j\frac{x^3-x^{j+2}}{j(j-1)} .
 \end{aligned}
$$
This uses a **positive** tail and the adjusted constant $B_*$. The earlier paper uses a negative tail with $B_{-1}$. These two conventions must stay paired with their respective constants. The summable majorant is $d/[j(j-1)]$. Each logarithmic term extends continuously to zero. Using $\int_0^1 x^a\log x\,dx=-1/(a+1)^2$ gives the elementary moments. For the tail the exact cancellation is
$$
 s(s+1)M_n\left(\frac{x^3-x^{j+2}}{j(j-1)}\right)
 =\frac1j-\frac1{j+s}.
$$
Since $s$ is even, $\beta_{j+s}=\beta_j$. Sum up to $N\ge s+1$ before cancelling. The result is $\sum_{j=2}^{s+1}\beta_j/j$ minus $\sum_{j=N+1}^{N+s}\beta_j/j$. The latter is at most $sd/(N+1)$ and tends to zero. No divergent infinite sums have been separated.

After multiplying the full elementary moment by $s(s+1)$, the result is
$$
 J/2-3/2+\frac1{s-1}+\frac{k}{s}-\frac{o}{s+1}
 +\sum_{j=2}^{s+1}\frac{\beta_j}j +(s+1)u-sW/2.
$$
The last two summands in the finite sum are $e/s$ and $o/(s+1)$. Since $k+e=1$, this is $H_s+(s+1)u-sW/2$. Consequently $M_n(E-A)=M_n(Z)$ for every odd $n$. Section 3 gives $E-A=Z$ on the whole interval. [Elementary.lean](../weakpnt/RHRedWeakPNT/M40/Elementary.lean) proves this calculation using a finite cancellation before taking the limit.

## 5. The integrated identity and remainder

For $y\ge8$, evaluate at $x=1/y$ and multiply by $y^3$. The exact identity is
$$
 \begin{aligned}
 \operatorname{primitiveTotal}(q,y)-y^2/2+\sum_z\operatorname{zeroTerm}(y,z)
 &=y[k(\log y-1)+b]+R_*(y),\\
 R_*(y)&=o(\log y+1)-B_*+
 \sum_{j\ge2}\beta_j\frac{1-y^{1-j}}{j(j-1)}.
 \end{aligned}
$$
The coefficients depend only on $q$. By [the conductor and character estimates](https://github.com/randogelist/attack-on-stokes/blob/48fc651fb9f04834ef78c4c58226af1e595ed817/rh-red/weakpnt/RHRedWeakPNT/M149/ZeroFormula.lean#L104-L142), [the sign of the slope](https://github.com/randogelist/attack-on-stokes/blob/6fce3a46fd4164ecfaf5040c2032d6c481ac6df3/rh-red/weakpnt/RHRedWeakPNT/M149/EulerSlope.lean#L88-L106) and the first sample, $0\le W\le J\le3+d\log q$. From $0\le u\le3W/2$ and $0\le o\le e\le d$ obtain
$$
 |k|\le d,\qquad -5/2-d\le b\le 2J-5/2,\qquad -3\le B_*\le d(1+\log q).
$$
In particular $|b|\le d(6+3\log q)$. The positive series is at most $d$. Using $\log y\le2(\sqrt y-1)$ and $|B_*|\le d(4+\log q)$ gives $|R_*(y)|\le d\sqrt y(26+\log q)$ with slack. This is precisely the required remainder.

## 6. From estimates to the machine

The [bridge](../weakpnt/RHRedWeakPNT/M40/Bridge.lean) extracts the mass and the shift and applies [the finite-premise implication](../weakpnt/RHRedWeakPNT/M40/Direct.lean). The [BA089 package](../ba089/lakefile.toml) imports the analytic proofs and the machine in a single target. The [axiom reports](../ba089/AXIOMS.txt) show the standard three axioms for both analytic conclusions and for the implication with explicit finite comparisons. The version with GRH as its only hypothesis uses native evaluation for those comparisons.

Run `python check-bridges.py` from this folder to test the algebra independently over the rationals. The script checks 235 correction identities and 23,040 single terms for five choices of parity counts. It covers finite arithmetic only.
