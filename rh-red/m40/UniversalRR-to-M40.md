# The Dirichlet GRH ↔ RR theorem and the route to M40

**Endpoint map · 23 December 2026**  
[Leaner 2 run](https://github.com/randogelist/test/actions/runs/51083588230/job/157734967888) · [Exact theorem](https://github.com/randogelist/attack-on-stokes/blob/8852ae32e986c46d6ca8613c31f433f2164ef37f/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/UNIVERSAL_RIEMANN_REBIRTH_RESOLVENT/main.lean#L15-L26) · [Run records](ENDPOINTS.json) · [BA-089](../ba089/README.md)

## 1. The primitive character theorem

RR here means **Riemann Rebirth Resolvent**. For every fixed $a>1/2$ the [cached root](https://github.com/randogelist/attack-on-stokes/blob/8852ae32e986c46d6ca8613c31f433f2164ef37f/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/UNIVERSAL_RIEMANN_REBIRTH_RESOLVENT/main.lean#L15-L26) proves
$$
 \mathrm{DIRICHLET\_GRH}\quad\Longleftrightarrow\quad
 \forall d\text{ primitive},\ D_d(a)=0.
$$
This is an unconditional equivalence. Applying its forward implication requires GRH alone. No extra zero-expansion or remainder hypothesis occurs in the statement. The theorem does not prove either side independently.

~~~lean
theorem UNIVERSAL_RIEMANN_REBIRTH_RESOLVENT (a : ℝ) (ha : 1/2 < a) :
    TheEndOfRH.DIRICHLET_GRH ↔
      ∀ d : TheEndOfRH.PrimitiveDirichletFactor, UniversalRR.defect d a = 0
~~~

The left side is [primitive Dirichlet GRH](https://github.com/randogelist/attack-on-stokes/blob/8852ae32e986c46d6ca8613c31f433f2164ef37f/The_end_of_rh/DirichletGRH/Statement.lean#L11-L23), with the [open-strip condition](https://github.com/randogelist/attack-on-stokes/blob/8852ae32e986c46d6ca8613c31f433f2164ef37f/langlands-assembly/LanglandsAssembly/PoissonLelongCore.lean#L190-L194). M40's [DirichletLZerosOnLine](https://github.com/randogelist/attack-on-stokes/blob/8852ae32e986c46d6ca8613c31f433f2164ef37f/LeanCutout/Library/AHVR-4330-v6/file_0000000074588243b694003a9dc7fac8-v1/dependencies/compact-4330/project/src/Statements.lean#L10-L16) quantifies over all characters. Its restriction to primitive characters gives the left side. The conductor-one factor is included.

## 2. What the defect measures

Write $H_d(z)=\Xi_d(1/2+z)/\Xi_d(3)$ and let $z_i=\beta_i+i\gamma_i$ range over its distinct zeros. The mass $m_i$ is [analytic order](https://github.com/randogelist/attack-on-stokes/blob/8852ae32e986c46d6ca8613c31f433f2164ef37f/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandDivisor.lean#L120-L132). The [normalization](https://github.com/randogelist/attack-on-stokes/blob/8852ae32e986c46d6ca8613c31f433f2164ef37f/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandPrimitive.lean#L27-L32) agrees with AHVR, and [division by the value at 3 cancels](https://github.com/randogelist/attack-on-stokes/blob/8852ae32e986c46d6ca8613c31f433f2164ef37f/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/UNIVERSAL_RIEMANN_REBIRTH_RESOLVENT/Spine/Dirichlet.lean#L35-L44) in the logarithmic derivative. Define
$$
 R_d(a)=\Re\frac{\Xi_d'}{\Xi_d}(1/2+a),\qquad
 C_d(a)=\sum_{\beta_i=0}m_i\frac{a}{a^2+\gamma_i^2}.
$$
The [full expansion](https://github.com/randogelist/attack-on-stokes/blob/8852ae32e986c46d6ca8613c31f433f2164ef37f/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/UNIVERSAL_RIEMANN_REBIRTH_RESOLVENT/Spine/Dirichlet.lean#L60-L72) and [loss decomposition](https://github.com/randogelist/attack-on-stokes/blob/8852ae32e986c46d6ca8613c31f433f2164ef37f/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/UNIVERSAL_RIEMANN_REBIRTH_RESOLVENT/Spine/Defect.lean#L19-L80) give, before assuming GRH,
$$
 D_d(a)=R_d(a)-C_d(a)
 =\sum_{\beta_i\ne0}m_i\frac{a-\beta_i}{(a-\beta_i)^2+\gamma_i^2}.
$$
Every term on the right is strictly positive because $\beta_i<1/2<a$. A single off-line zero therefore witnesses a positive defect at every allowed shift. Each central zero contributes its full multiplicity divided by $a$ to $C_d(a)$.

The expansion is supplied inside the proof. [Primitive.order](https://github.com/randogelist/attack-on-stokes/blob/8852ae32e986c46d6ca8613c31f433f2164ef37f/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandPrimitive.lean#L130-L150) provides the growth estimate. [Completed.rr_expansion](https://github.com/randogelist/attack-on-stokes/blob/8852ae32e986c46d6ca8613c31f433f2164ef37f/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/UNIVERSAL_RIEMANN_REBIRTH_RESOLVENT/Spine/Expansion.lean#L113-L123) uses Euler polynomials, convergence near the roots and a tail estimate, then [reflection](https://github.com/randogelist/attack-on-stokes/blob/8852ae32e986c46d6ca8613c31f433f2164ef37f/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/UNIVERSAL_RIEMANN_REBIRTH_RESOLVENT/Spine/Reflection.lean#L73-L97) removes the pairing.

## 3. Exact mathematical endpoints

| Lean name | What it supplies |
|---|---|
| [UniversalRR.full_expansion](https://github.com/randogelist/attack-on-stokes/blob/8852ae32e986c46d6ca8613c31f433f2164ef37f/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/UNIVERSAL_RIEMANN_REBIRTH_RESOLVENT/Spine/Dirichlet.lean#L60-L63) | Summation of all weighted poles to $R_d(a)$, without GRH. |
| [UniversalRR.critical_summable](https://github.com/randogelist/attack-on-stokes/blob/8852ae32e986c46d6ca8613c31f433f2164ef37f/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/UNIVERSAL_RIEMANN_REBIRTH_RESOLVENT/Spine/Dirichlet.lean#L64-L67) | Convergence of the critical-line sum, without GRH. |
| [UniversalRR.off_hasSum and lower_bound](https://github.com/randogelist/attack-on-stokes/blob/8852ae32e986c46d6ca8613c31f433f2164ef37f/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/UNIVERSAL_RIEMANN_REBIRTH_RESOLVENT/Spine/Dirichlet.lean#L68-L82) | Exact defect and a strictly positive obstruction from each off-line zero. |
| [UniversalRR.character_iff](https://github.com/randogelist/attack-on-stokes/blob/8852ae32e986c46d6ca8613c31f433f2164ef37f/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/UNIVERSAL_RIEMANN_REBIRTH_RESOLVENT/Spine/Dirichlet.lean#L84-L100) | The individual primitive character statement is equivalent to zero defect. |
| [UniversalRR.shift_iff](https://github.com/randogelist/attack-on-stokes/blob/8852ae32e986c46d6ca8613c31f433f2164ef37f/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/UNIVERSAL_RIEMANN_REBIRTH_RESOLVENT/Spine/Dirichlet.lean#L101-L104) | For a fixed character, vanishing at any one admissible shift implies vanishing at every admissible shift. |
| [UniversalRR.unbundled](https://github.com/randogelist/attack-on-stokes/blob/8852ae32e986c46d6ca8613c31f433f2164ef37f/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/UNIVERSAL_RIEMANN_REBIRTH_RESOLVENT/main.lean#L28-L40) | Exposes modulus, primitive character and primitivity proof. |
| [UniversalRR.three_halves](https://github.com/randogelist/attack-on-stokes/blob/8852ae32e986c46d6ca8613c31f433f2164ef37f/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/UNIVERSAL_RIEMANN_REBIRTH_RESOLVENT/main.lean#L42-L45) | GRH iff every primitive defect vanishes at $a=1$, hence $s=3/2$. |
| [UniversalRR.one_shift_each](https://github.com/randogelist/attack-on-stokes/blob/8852ae32e986c46d6ca8613c31f433f2164ef37f/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/UNIVERSAL_RIEMANN_REBIRTH_RESOLVENT/main.lean#L47-L57) | GRH iff each primitive character has at least one admissible zero-defect shift. |
| [Completed.rr_prime_eq](https://github.com/randogelist/attack-on-stokes/blob/8852ae32e986c46d6ca8613c31f433f2164ef37f/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/UNIVERSAL_RIEMANN_REBIRTH_RESOLVENT/Spine/Defect.lean#L113-L119) | The same real log derivative equals the factor log derivative minus the real part of an Euler series. |

The full namespace of the last entry starts with `Secondgen.Admission.OddURH.GrandReadout`. At zero twist the [Euler label](https://github.com/randogelist/attack-on-stokes/blob/8852ae32e986c46d6ca8613c31f433f2164ef37f/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03Labels.lean#L98-L103) is $\chi(n)\Lambda(n)/\log n$ for $n\ge2$. The [twist](https://github.com/randogelist/attack-on-stokes/blob/8852ae32e986c46d6ca8613c31f433f2164ef37f/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXHeckeEulerTwist.lean#L55-L65) leaves that coefficient unchanged. Applying `LSeries.logMul` restores the von Mangoldt weight. This is the prime-side connection.

## 4. From one shift to all M40 samples

The Lean forward implication is `(UNIVERSAL_RIEMANN_REBIRTH_RESOLVENT a ha).mp hgrh d`. Since the defect is defined as $R_d(a)-C_d(a)$, zero defect together with critical summability supplies a convergent critical-line expansion. The following short example illustrates the implication. It is an uncompiled example. The checked M40 proof uses `full_expansion` directly.

~~~lean
open TheEndOfRH UniversalRR

example (hgrh : DIRICHLET_GRH) (d : PrimitiveDirichletFactor)
    (a : ℝ) (ha : 1/2 < a) :
    HasSum ((centeredData d).rrLine a)
      (deriv (xi d) (1/2 + (a : ℂ)) / xi d (1/2 + (a : ℂ))).re := by
  have hd := (UNIVERSAL_RIEMANN_REBIRTH_RESOLVENT a ha).mp hgrh d
  unfold UniversalRR.defect at hd
  rw [sub_eq_zero.mp hd]
  exact (critical_summable d a ha).hasSum
~~~

Set $s=1/2+a$. The [M40 kernel](https://github.com/randogelist/attack-on-stokes/blob/35cc1d4f4ae841b322d6daa99b43bb48c48d075b/rh-red/weakpnt/RHRedWeakPNT/M40/Resolvent.lean#L18-L28) is exactly $p_s(t)=a/(a^2+t^2)$.

| Use | Real argument $s$ | Centered shift $a$ |
|---|---|---|
| Cached `three_halves` | $3/2$ | $1$ |
| M40 mass | $2$ | $3/2$ |
| General moment $n\ge0$ | $n+3$ | $n+5/2$ |
| Odd moment $2k+1$ used in Lean | $2k+4$ | $2k+7/2$ |
| Correction $P(1)$ | $1$ | $1/2$, outside the theorem |

At $s=2$, twice the kernel is $3/(9/4+t^2)$. At $s=n+3$ the same primitive roots supply each subsequent sample. The correction at $s=1$ is a spectral sum, well defined because $0\le p_1(t)\le3p_2(t)$. It requires no evaluation of the singular Euler expression at one.

A single shift is enough to detect GRH because the defect uses the actual zeros. An arbitrary positive spectrum matching one scalar value would not determine the other samples.

## 5. What follows for a whole modulus

For a fixed $q\ge2$ sum over all $\chi\bmod q$ using their primitive inducers $\chi^*$. Put
$$
 \Delta_q(a)=\sum_{\chi\bmod q}D_{\chi^*}(a).
$$
**Paper corollary.** For any fixed $a>1/2$, primitive Dirichlet GRH is equivalent to $\Delta_q(a)=0$ for every $q\ge2$. The forward direction sums the character identities. Conversely, each summand is nonnegative, so a zero total forces each defect to vanish. Every primitive conductor $f\ge2$ appears at level $q=f$. Conductor one appears at level two.

In particular, at $a=3/2$ the equality at two for the actual critical zeros already detects GRH. Recovering the smoothed prime sum uses further samples. The [even-sample proof](EVEN_SAMPLES.md) sums the responses of the primitive inducers, including the conductor-one pole correction, at $s=2,4,6,\ldots$. The level-wise converse above is a paper corollary. The M40 implication only uses the forward direction.

## 6. How the checked M40 proof uses RR

[Zeros.lean](../ba089/BA089/Zeros.lean) transfers the full pole expansion to the level characters, retaining the analytic multiplicities of their strip zeros. GRH then fixes each real part at one half. [Arithmetic.lean](../ba089/BA089/Arithmetic.lean) supplies the Euler and gamma terms at the same arguments. [Samples.lean](../ba089/BA089/Samples.lean) equates the two sums. This establishes the mass and the identities needed for the [compact moment argument](EVEN_SAMPLES.md).

The resulting [theorem](../ba089/BA089/Main.lean) assumes Dirichlet GRH and proves acceptance on each prescribed fresh input. Its finite check uses native evaluation.

## 7. Evidence

[Leaner 2](https://github.com/randogelist/test/actions/runs/51083588230/job/157734967888) checked the primitive RR theorem at [`8852ae32e986`](https://github.com/randogelist/attack-on-stokes/commit/8852ae32e986c46d6ca8613c31f433f2164ef37f) on 22 December 2026. Its [immutable request](https://github.com/randogelist/test/blob/a7750c7477967df42f8f31cbaa6f9f227a3c9908/requests/urr-resolvent-e02-8852ae32e986-r1.json) targeted the RR main module in `OZDI_asym`. All 13 reported declarations used only the standard three axioms.

[Leaner 1](https://github.com/randogelist/test/actions/runs/51427380090/job/158911278104) checked the full implication on 23 December at [`cdb19418d62b`](https://github.com/randogelist/attack-on-stokes/commit/cdb19418d62b037ab15baf9ce5df737b0ce12854). The [manifest](ENDPOINTS.json) records both jobs separately. The [axiom report](../ba089/AXIOMS.txt) identifies the native finite check.
