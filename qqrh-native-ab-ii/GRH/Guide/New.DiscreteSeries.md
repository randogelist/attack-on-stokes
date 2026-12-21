# New.DiscreteSeries

[All topics](README.md) · [RH entry](../../qqrh-part-a/QQRH_PartA/Combined.lean)

## New.DiscreteSeries.MinorExpansion

[Source](../../GRH/src/New/DiscreteSeries/MinorExpansion.lean) · 106 lines in the indexed edition

```text
Part of: Discrete series coefficients near 1 and explicitly large Bessel functions (see
New.DiscreteSeries.RestrictionLemma).

This file: Second-order expansion of log principal minors near 1 with absolute error constants.
```

**Imports**  [`Lib.General.LinearAlgebra.FramedCoefficient`](Lib.General.md#libgenerallinearalgebraframedcoefficient)

**Used by**  [`New.DiscreteSeries.GaussianShape`](New.DiscreteSeries.md#newdiscreteseriesgaussianshape)

## New.DiscreteSeries.GaussianShape

[Source](../../GRH/src/New/DiscreteSeries/GaussianShape.lean) · 96 lines in the indexed edition

```text
Part of: Discrete series coefficients near 1 and explicitly large Bessel functions (see
New.DiscreteSeries.RestrictionLemma).

This file: Near 1 the coefficient is explicit phase times real factor, uniform error.
```

**Imports**  [`New.DiscreteSeries.MinorExpansion`](New.DiscreteSeries.md#newdiscreteseriesminorexpansion), [`Lib.DiscreteSeries.FlenstedJensen.TailBounds`](Lib.DiscreteSeries.md#libdiscreteseriesflenstedjensentailbounds)

**Used by**  [`New.DiscreteSeries.TwoFactorSetup`](New.DiscreteSeries.md#newdiscreteseriestwofactorsetup)

## New.DiscreteSeries.TwoFactorSetup

[Source](../../GRH/src/New/DiscreteSeries/TwoFactorSetup.lean) · 145 lines in the indexed edition

```text
Part of: Discrete series coefficients near 1 and explicitly large Bessel functions (see
New.DiscreteSeries.RestrictionLemma).

This file: Steep parameters, phase cancellation; integrand is large only near diagonal U(X).
```

**Imports**  [`New.DiscreteSeries.GaussianShape`](New.DiscreteSeries.md#newdiscreteseriesgaussianshape)

**Used by**  [`New.DiscreteSeries.RestrictionLemma`](New.DiscreteSeries.md#newdiscreteseriesrestrictionlemma), [`New.DiscreteSeries.BesselExistence`](New.DiscreteSeries.md#newdiscreteseriesbesselexistence)

## New.DiscreteSeries.RestrictionLemma

[Source](../../GRH/src/New/DiscreteSeries/RestrictionLemma.lean) · 232 lines in the indexed edition

```text
Discrete series coefficients near 1 and explicitly large Bessel functions. Near 1 a discrete
series coefficient of U(p,q) is an explicit phase times a real factor in [0,1], with uniform error,
and Laplace's method then gives Bessel functions and restriction periods that are explicitly large
at points of controlled size. The integral formula for coefficients, non-vanishing of periods and
fixed-rank asymptotics for coherent states are known. Related work: Nelson–Venkatesh, The orbit
method and analysis of automorphic forms, 2021; H. He, On the Gan–Gross–Prasad conjecture for
U(p,q), 2017; B. Sun, Matrix coefficients of cohomologically induced representations, 2007.

Part of: Every row pairs with a restriction of explicit level (see New.Exchange.RowsReached).

This file: Period of deep-level Poincaré series equals main term up to explicit error. Explicit
lower bound for oscillating integral of two coefficients over a subgroup. Cauchy matrix of
controlled size at which the phases of a restriction period cancel.
```

**Imports**  [`New.DiscreteSeries.TwoFactorSetup`](New.DiscreteSeries.md#newdiscreteseriestwofactorsetup), [`Lib.Weil.DualPair.ModularDataDecay`](Lib.Weil.md#libweildualpairmodulardatadecay)

**Used by**  [`New.Exchange.SteepParameters`](New.Exchange.md#newexchangesteepparameters)

## New.DiscreteSeries.BesselExistence

[Source](../../GRH/src/New/DiscreteSeries/BesselExistence.lean) · 220 lines in the indexed edition

```text
Part of: Discrete series coefficients near 1 and explicitly large Bessel functions (see
New.DiscreteSeries.RestrictionLemma).

This file: Record tying a Bessel system to its weight, degree and discrete series projector. Point
of controlled size, from Lagrange weights, where the Bessel phases cancel. A discrete series Bessel
function explicitly large at a point where phases cancel.
```

**Imports**  [`Lib.General.Algebra.ZerosCostDegree`](Lib.General.md#libgeneralalgebrazeroscostdegree), [`New.RealPlace.BesselOrthonormal`](New.RealPlace.md#newrealplacebesselorthonormal), [`New.DiscreteSeries.TwoFactorSetup`](New.DiscreteSeries.md#newdiscreteseriestwofactorsetup)

**Used by**  [`New.RealPlace.BesselCut`](New.RealPlace.md#newrealplacebesselcut), [`New.Filling.PoincareSeries`](New.Filling.md#newfillingpoincareseries)
