# BA-089 · Dirichlet GRH implies M40 acceptance

[Leaner 1 checked the full implication](https://github.com/randogelist/test/actions/runs/51427380090/job/158911278104) at [`cdb19418d62b`](https://github.com/randogelist/attack-on-stokes/blob/cdb19418d62b037ab15baf9ce5df737b0ce12854/rh-red/ba089/BA089/Main.lean) on 23 December 2026. The theorem in [BA089.Main](BA089/Main.lean) is

```lean
GPArithmetic.M40.allYes_of_dirichlet :
  DirichletLZerosOnLine → GPArithmetic.M40.AllYes
```

For each $q\ge 2$ and $n\ge 0$, the run from `singleInput (2 ^ A q n) (B q n)` reaches YES at some finite time. This covers $n=0$ and both parities. The input is supplied separately for each pair. The time may depend on the pair. The hypothesis covers all positive moduli, including conductor one.

## How the proof works

1. [Zeros](BA089/Zeros.lean) identifies each level character and strip zero with a root of its inducing primitive completion. It preserves analytic order and keeps the character label. [Arithmetic](BA089/Arithmetic.lean) sums the primitive Euler responses, including the principal polar terms and the exceptional parity at modulus two.
2. [Samples](BA089/Samples.lean) equates the two sums at $s=2r+2$. At $s=2$ this gives `HadamardIdentity` under GRH. At $s=2n+4$ the same equality gives exactly the odd moments needed for the integrated formula.
3. [Prime](../weakpnt/RHRedWeakPNT/M40/Prime.lean), [Elementary](../weakpnt/RHRedWeakPNT/M40/Elementary.lean) and [Spectral](../weakpnt/RHRedWeakPNT/M40/Spectral.lean) compute the three compact profiles. [Exchange](../weakpnt/RHRedWeakPNT/M40/Exchange.lean) interchanges integrals and countable sums. The spectral calculation sums directly over character-labelled zeros.
4. [Bridge](../weakpnt/RHRedWeakPNT/M40/Bridge.lean) reduces equality of odd moments to ordinary moment uniqueness. Indeed, for continuous $f$ on $[0,1]$,
   $$\int_0^1 u^n f(\sqrt{u})\,du=2\int_0^1 x^{2n+1}f(x)\,dx.$$
   Equality of the transformed functions at $u=x^2$ recovers equality at every $x$, including zero. The [fixed bounds](../weakpnt/RHRedWeakPNT/M40/Bounds.lean) now yield `PerronEstimates`. The [existing grid and machine theorems](../weakpnt/RHRedWeakPNT/M40/Direct.lean) finish the implication.

## What Lean checked

| Declaration in `GPArithmetic.M40` | Inputs | Reported axioms |
|---|---|---|
| `BridgeDraft.mass_of_grh` | Dirichlet GRH | Standard three |
| `BridgeDraft.perron_of_grh` | Dirichlet GRH | Standard three |
| `allYes_of_dirichlet_with_finite` | Finite comparisons and Dirichlet GRH | Standard three |
| `allYes_of_dirichlet` | Dirichlet GRH | Standard three plus native evaluation |
| `accepts_of_dirichlet` | Dirichlet GRH and a pair with $q\ge 2$ | Standard three plus native evaluation |

The [compiler report](AXIOMS.txt) lists `propext`, `Classical.choice` and `Quot.sound`. The [finite check](../weakpnt/RHRedWeakPNT/M149/ArithmeticChecks.lean) adds `Check.computed._native.native_decide.ax_1_1` for the 20,041 pairs with $2\le q<100$ and $q<n<256$. The proof assumes Dirichlet GRH throughout. It makes no claim about a converse or a blank-tape search.

The [immutable request](https://github.com/randogelist/test/blob/ac0c9a2e1fab3227fc78b850dbf87bd75480326f/requests/m40-grh-e01-cdb19418d62b-r6.json) targeted `+BA089.Main:leanArts` in `rh-red/ba089`. Attempt 1 finished with exit code 0 after 10,062 jobs including dependencies. This is a scoped native work pass. Final certification and database admission are separate.

[Machine and checks](../m40/README.md) · [Even samples](../m40/EVEN_SAMPLES.md) · [Endpoint manifest](../m40/ENDPOINTS.json) · [Paper argument](../m40/GRH-RR-M40-B-Tier.md)
