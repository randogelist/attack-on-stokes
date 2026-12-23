# Reduced forward implication for M149

The [reduced proof](../weakpnt/RHRedWeakPNT/M149/ReducedForward.lean) starts with Dirichlet GRH and ends at nonhalting of the literal 149-state machine. The two remaining analytic hypotheses are explicit. The [reverse theorem](VERIFICATION.md) uses neither of them.

## Analytic inputs

[Reduction.lean](../weakpnt/RHRedWeakPNT/M149/Reduction.lean) derives the gamma, zeta and Euler-product estimates. Its `gridFormula_of_identities` replaces the earlier assumption of the full grid bound with two ingredients from [ZeroFormula.lean](../weakpnt/RHRedWeakPNT/M149/ZeroFormula.lean).

1. `HadamardIdentity` gives the averaged sum of the weighted zeros at 2 in terms of primitive conductors, the gamma term and the logarithmic derivatives.
2. `DirichletLZerosOnLine → PerronEstimates` supplies the bound after the Perron contour shift under GRH. The two Laurent coefficients for each modulus must work for all real arguments $y\ge 8$.

The proof combines the resulting grid bound with [the finite scan](../RHRed/GIGAGP/M149Proof/Scan.lean) to obtain the product inequality at every admissible pair. A halt would give a strict violation by [`halt_iff_violation`](../weakpnt/RHRedWeakPNT/M149/Trajectory.lean), contradicting that inequality.

## Finite check

`Check.finiteComparisons` proves that `Check.allRows = true` implies the required 20,041 comparisons. The [integer replay](check-weights.cjs) provides an independent computation outside Lean.

The [native version](../weakpnt/RHRedWeakPNT/M149/ReducedForwardNative.lean) supplies `Check.computed` from [ArithmeticChecks.lean](../weakpnt/RHRedWeakPNT/M149/ArithmeticChecks.lean). Its endpoint in `GPArithmetic.M149.Trajectory` is

```lean
theorem nonhalt_of_grh_reduced_native
    (hh : HadamardIdentity) (hp : DirichletLZerosOnLine → PerronEstimates)
    (h : DirichletLZerosOnLine) : ¬ Machine.HaltsOnBlank
```

| Theorem | Required inputs | Axiom report |
|---|---|---|
| `grh_of_nonhalt` | M149 never halts on the blank tape | Standard three |
| `nonhalt_of_grh_reduced` | GRH, both analytic inputs and `Check.allRows = true` | Standard three |
| `nonhalt_of_grh_reduced_native` | GRH and both analytic inputs | Standard three plus native evaluation |
| `grh_iff_nonhalt_reduced_native` | Both analytic inputs | Standard three plus native evaluation |

The standard three are `propext`, `Classical.choice` and `Quot.sound`. The two native results additionally trust `Check.computed._native.native_decide.ax_1_1` for the finite check.

## Leaner 2 verification

The combined build checked both versions of the forward proof.

| Field | Verified value |
|---|---|
| Source | [`6fce3a46fd4164ecfaf5040c2032d6c481ac6df3`](https://github.com/randogelist/attack-on-stokes/commit/6fce3a46fd4164ecfaf5040c2032d6c481ac6df3) |
| Worker | `leaner-e-02` |
| Package | `rh-red/weakpnt` |
| Target | `+RHRedWeakPNT.M149.ReducedForwardNative:leanArts` |
| Request | [`m149-reduced-native-e02-6fce3a46fd41-r1`](https://github.com/randogelist/test/blob/096bbe4f9c3a31c23c740d3eb9ce1eff5974da62/requests/m149-reduced-native-e02-6fce3a46fd41-r1.json) |
| Run | [51405407645, attempt 1](https://github.com/randogelist/test/actions/runs/51405407645) |
| Result | 8,783 jobs, exit 0 at 2026-12-23 18:22:52 UTC |

The forward statement remains conditional on the two analytic inputs. The build does not prove GRH or determine whether the machine halts.
