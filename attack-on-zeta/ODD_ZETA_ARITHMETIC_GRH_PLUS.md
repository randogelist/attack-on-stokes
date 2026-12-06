# ODD_ZETA_ARITHMETIC_GRAND_RH_PLUS

Date: 6 December 2026  
Branch: main  
Target: B-Tier  
Status: named conjectural target; prepared source; not native-verified

## 1. Selected target

The project-native generalized-RH target is

\[
\boxed{
\mathrm{ODD\_ZETA\_ARITHMETIC\_GRAND\_RH\_PLUS}
:=
\mathrm{GRAND\_RH\_PLUS}(F)
\land
\mathcal E_{A\to\mathrm{CZO}}.
}
\]

Here `F` and `A` are the exact selected Langlands family and arithmetic data
from `SoftATierExactPLSIMasterClosure.exactMasterBridgePackage`, and

\[
\mathcal E_{A\to\mathrm{CZO}}
:\Longleftrightarrow
\mathrm{FiniteArithmeticBound}(A)
\Longrightarrow
\mathrm{CONJECTURE\_ZETA\_ODD}.
\]

This is deliberately called **Arithmetic Grand RH Plus**, not ordinary GRH.
The first component is zero-location. The second component is the missing
primitive-content theorem converting the actual finite prime--Laguerre bound
into the canonical Euler--Hankel cross-checks

\[
B\Delta_{k,J,n}<q_{k,J,n}.
\]

No direct irrationality assertion is stored in either component.

The formal target is defined in
[`OddZetaArithmeticGRHPlus.lean`](OddZetaConditional/OddZetaArithmeticGRHPlus.lean).

## 2. Minimal Riemann version

The smaller target is

\[
\boxed{
\mathrm{ODD\_ZETA\_ARITHMETIC\_RH\_PLUS}
:=
\mathrm{RH}
\land \mathcal A_\zeta
\land \mathcal E_\zeta.
}
\]

`A_zeta` is the explicit Riemann prime--Laguerre analytic package:

1. the literal Euler-product/Laguerre Taylor identity;
2. absolute prime-moment summability;
3. the explicit Laguerre tail envelope;
4. zero-free Taylor control.

`E_zeta` is `CONJECTURE_RH_ODD_ZETA_EXTRACTION`, the finite extraction
package defined in `RHToOddZetaFiniteArithmetic.lean`.

The existing source proves

\[
\mathrm{ODD\_ZETA\_ARITHMETIC\_RH\_PLUS}
\Longrightarrow
\forall k\ge1,\quad \zeta(2k+1)\notin\mathbb Q.
\]

## 3. Why standard RH or GRH is not the correct final target

For one canonical section, put

\[
\gamma_{k,J,n}
=q_{k,J+1,n}(\rho_{k,J+1,n}-\rho_{k,J,n})
=\frac{\Delta_{k,J,n}}{q_{k,J,n}}.
\]

At its arithmetic slope, QQRH is equivalent to

\[
(\Re\rho-1/2)^2\le \gamma_{k,J,n}(\Im\rho)^2.
\]

RH makes the left side zero. The inequality then holds for every positive
`gamma`, so it cannot force `gamma -> 0`. Therefore neither RH nor a broader
zero-line GRH, by zero geometry alone, controls the reduced denominator or
the determinant gcd.

The plus component is exactly the missing arithmetic amplification.

## 4. Exact project interconnections

Under the existing selected master alignment and equivalence conditions, the
new target is equivalent to each of the following conjunctions:

\[
\boxed{
\begin{aligned}
\mathrm{ODD\_ZETA\_ARITHMETIC\_GRAND\_RH\_PLUS}
&\Longleftrightarrow
\mathrm{FiniteArithmeticBound}(A)\land\mathcal E_{A\to\mathrm{CZO}}\\
&\Longleftrightarrow
\mathrm{GlobalPLSI}(F)\land\mathcal E_{A\to\mathrm{CZO}}\\
&\Longleftrightarrow
\mathrm{AHVRPNTResolventExhaustion}(F)\land
\mathcal E_{A\to\mathrm{CZO}}.
\end{aligned}
}
\]

The existing arithmetic atlas additionally permits the same extraction
component to be conjoined with the selected Hardy approximation, inverse-L2
energy, Gram closure, or Jensen closure nodes. The existing local/global
master allows analogous conjunctions with Grand RH plus Ramanujan and with
Universal RH plus. These are extensions of one selected arithmetic target,
not separate claims that zero-location alone proves extraction.

## 5. Main consequence

The formal chain is

\[
\boxed{
\begin{aligned}
\mathrm{ODD\_ZETA\_ARITHMETIC\_GRAND\_RH\_PLUS}
&\Longrightarrow
\mathrm{FiniteArithmeticBound}(A)\\
&\Longrightarrow
\mathrm{CONJECTURE\_ZETA\_ODD}\\
&\Longrightarrow
\forall k\ge1,\quad\zeta(2k+1)\notin\mathbb Q.
\end{aligned}
}
\]

The second implication is the plus/content component. The final implication
is the previously constructed uniform odd-zeta theorem.

## 6. A quantitative form of the plus component

Let

\[
d_{k,J,n}=\frac{\gamma_{k,J,n}}{1+\gamma_{k,J,n}}.
\]

A strong sufficient form of the extraction component is the existence, for
every `k`, of `A_k > 0`, `R_k > 1`, and prescribed section maps `J_k(m)` and
`n_k(m)` such that

\[
\boxed{
d_{k,J_k(m),n_k(m)}
\le A_k\frac{1+\|F_A(m)\|}{R_k^m}.}
\]

Subexponentiality of the actual finite prime--Laguerre statistic `F_A` then
forces the canonical defect to zero.

If adjacent integral pencils are `A_0 X-B_0` and `A_1 X-B_1`, with

\[
g_1=\gcd(A_1,|B_1|),\qquad C=A_0B_1-B_0A_1>0,
\]

then

\[
\gamma=\frac{C}{A_0g_1},
\qquad
 d=\frac{C}{A_0g_1+C}.
\]

Thus the quantitative target is a primitive-content amplification

\[
\frac{A_0g_1}{C}
\gtrsim_k
\frac{R_k^m}{1+\|F_A(m)\|}.
\]

This is the sharp arithmetic theorem to attack.

## 7. Standard-name alternatives

Three naming layers are useful:

| Name | Scope | Strength |
|---|---|---|
| `ODD_ZETA_ARITHMETIC_RH_PLUS` | Riemann zeta only | Minimal target for the actual odd values |
| `ODD_ZETA_DIRICHLET_GRH_PLUS` | Primitive Dirichlet family plus characterwise extraction | Natural residue-class strengthening |
| `ODD_ZETA_ARITHMETIC_GRAND_RH_PLUS` | Selected automorphic/PLSI/AHVRPNT family | Best project-wide interconnection target |

The middle target should eventually use character orthogonality and uniform
prime--Laguerre windows to control prime valuations of the determinant
content. It is not yet a separate Lean definition because the required
characterwise extraction statistic has not been fixed uniquely.

## 8. Independent motivic target

A stronger external target is period-map injectivity for the mixed Tate odd
zeta motives. This would attack algebraic independence of the odd zeta values,
not merely irrationality. It is structurally compatible with the project's
linear-form and determinant work, but it does not replace the analytic
RH/PLSI/AHVRPNT chain. It should remain a separate motivic branch.

## 9. Evidence boundary

The new module declares no axiom and no inhabitant of either target. It is a
prepared target and receiver. No worker was assigned, and no native work pass,
final certification, database admission, or theorem-binary publication is
claimed.
