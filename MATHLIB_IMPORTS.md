# Mathlib import index

## Nativization meter

| Nativization | Closed | Open | Complete |
| --- | ---: | ---: | ---: |
| Direct Mathlib import sites | 52 | 409 | 11.3% |
| Distinct direct Mathlib import names | 17 | 186 | 8.4% |
| Active project modules building without external imports | 17 | 625 | 2.6% |
| Registered E0–E6 stages building without external imports | 0 | 7 | 0% |
| Published entrypoints building without external imports | 0 | 4 | 0% |

The full dependency graph still includes **8,312 Mathlib modules** and **378 modules from other external packages**.

A closed site is a reviewed replacement of one import in one project caller. A distinct import name closes when it has a verified replacement and no current direct callers. A project module or entrypoint closes when its full source closure builds in isolation with only the pinned Lean distribution.

[Every transitive Mathlib import](endpoints/native-imports/mathlib-imports.tsv) · [Current callers by import](endpoints/native-imports/direct-external.tsv) · [Replacement proofs](endpoints/native-imports/README.md#verified-replacements)

## Registered stages

A stage closes after its public module builds in isolation and exports the registered declaration using only Lean’s standard axioms.

| Stage | Declaration | Native build |
| --- | --- | --- |
| [E0 · Shared objects](MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/E0_Objects/MMObjects.lean) | `full_of_null_gap` | Open |
| [E1 · Finite sections](MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/E1_Sections/MMSections.lean) | `finiteTraces_exhaust` | Open |
| [E2 · Mass of all windows](MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/E2_WindowMass/MMWindowMass.lean) | `window_mass` | Open |
| [E3 · Window route](MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/E3_WindowRoute/MMWindowRoute.lean) | `frontier_of_windows` | Open |
| [E4 · Action route](MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/E4_ActionRoute/MMActionRoute.lean) | `frontier_of_actions` | Open |
| [E5 · Conditional assembly](MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/E5_Frontier/MMFrontier.lean) | `MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS_of_routes` | Open |
| [E6 · Consequence](MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/E6_Exceptions/MMExceptions.lean) | `sparse_exceptions` | Open |

E1 supporting proof [`TraceSections.least_cost`](MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/E1_Sections/FiniteTraceCore.lean) builds in isolation `!=!`.

E6 supporting proof [`exceptions_of_conull_trace`](MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS/E6_Exceptions/TraceExceptions.lean) builds in isolation `!=!`.

## Direct Mathlib imports

Each row gives the current number of project callers. Each `!=!` identifies a caller whose former import has a verified replacement.

| Mathlib import | Current direct callers | Verified replacements by caller |
| --- | ---: | --- |
| `Mathlib` | 6 | `!=!` `QFA.Endpoints.Energy.ProductBudget`, `!=!` `QFA.Endpoints.Representation.EnergyProfile`, `!=!` `QuasiFeffermanB.CaloricBarrier`, `!=!` `QuasiFeffermanB.CaloricKernel`, `!=!` `QuasiFeffermanB.ThetaGaussian`, `!=!` `QuasiFeffermanB.ThetaSchur`, `!=!` `SingularClosure.CriticalAdmissibleTimes`, `!=!` `SingularClosure.CriticalUniqueness`, `!=!` `SingularClosure.CubicBudget`, `!=!` `SingularClosure.LinearBudget`, `!=!` `SingularClosure.SixChannels` |
| `Mathlib.Algebra.BigOperators.Fin` | 2 | — |
| `Mathlib.Algebra.BigOperators.Ring.Finset` | 1 | — |
| `Mathlib.Algebra.Module.ZLattice.Summable` | 1 | — |
| `Mathlib.Algebra.MonoidAlgebra.Basic` | 1 | — |
| `Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset` | 1 | — |
| `Mathlib.Algebra.Order.BigOperators.Ring.Finset` | 2 | — |
| `Mathlib.Algebra.Order.Chebyshev` | 0 | `!=!` `Spine.Bridges.GraphFourierOrbits` |
| `Mathlib.Algebra.Order.Floor.Semiring` | 1 | — |
| `Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension` | 2 | — |
| `Mathlib.Analysis.Calculus.BumpFunction.InnerProduct` | 2 | — |
| `Mathlib.Analysis.Calculus.BumpFunction.Normed` | 2 | — |
| `Mathlib.Analysis.Calculus.ContDiff.Bounds` | 2 | — |
| `Mathlib.Analysis.Calculus.ContDiff.Defs` | 2 | — |
| `Mathlib.Analysis.Calculus.ContDiff.Deriv` | 5 | — |
| `Mathlib.Analysis.Calculus.ContDiff.FiniteDimension` | 3 | — |
| `Mathlib.Analysis.Calculus.ContDiff.Operations` | 4 | — |
| `Mathlib.Analysis.Calculus.Deriv.Basic` | 5 | — |
| `Mathlib.Analysis.Calculus.Deriv.Inv` | 1 | — |
| `Mathlib.Analysis.Calculus.Deriv.MeanValue` | 3 | — |
| `Mathlib.Analysis.Calculus.Deriv.Pow` | 1 | — |
| `Mathlib.Analysis.Calculus.Deriv.Slope` | 3 | — |
| `Mathlib.Analysis.Calculus.Deriv.Support` | 1 | — |
| `Mathlib.Analysis.Calculus.FDeriv.Add` | 2 | — |
| `Mathlib.Analysis.Calculus.FDeriv.Bilinear` | 2 | — |
| `Mathlib.Analysis.Calculus.FDeriv.Comp` | 1 | — |
| `Mathlib.Analysis.Calculus.FDeriv.Const` | 2 | — |
| `Mathlib.Analysis.Calculus.FDeriv.Symmetric` | 1 | — |
| `Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff` | 1 | — |
| `Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv` | 1 | — |
| `Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas` | 1 | — |
| `Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts` | 2 | — |
| `Mathlib.Analysis.Calculus.MeanValue` | 4 | — |
| `Mathlib.Analysis.Calculus.ParametricIntegral` | 3 | — |
| `Mathlib.Analysis.Calculus.SmoothSeries` | 2 | — |
| `Mathlib.Analysis.Calculus.TangentCone.Prod` | 1 | — |
| `Mathlib.Analysis.Calculus.TangentCone.Real` | 2 | — |
| `Mathlib.Analysis.Complex.Basic` | 5 | — |
| `Mathlib.Analysis.Complex.Hadamard` | 1 | — |
| `Mathlib.Analysis.Complex.Norm` | 1 | — |
| `Mathlib.Analysis.Complex.RealDeriv` | 2 | — |
| `Mathlib.Analysis.Complex.Trigonometric` | 1 | — |
| `Mathlib.Analysis.Convolution` | 1 | — |
| `Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff` | 3 | — |
| `Mathlib.Analysis.Distribution.FourierMultiplier` | 2 | — |
| `Mathlib.Analysis.Distribution.SchwartzSpace.Deriv` | 1 | — |
| `Mathlib.Analysis.Distribution.SchwartzSpace.Fourier` | 2 | — |
| `Mathlib.Analysis.Fourier.AddCircleMulti` | 5 | — |
| `Mathlib.Analysis.Fourier.Convolution` | 2 | — |
| `Mathlib.Analysis.Fourier.FourierTransformDeriv` | 2 | — |
| `Mathlib.Analysis.Fourier.LpSpace` | 4 | — |
| `Mathlib.Analysis.FunctionalSpaces.SobolevInequality` | 2 | — |
| `Mathlib.Analysis.InnerProductSpace.Adjoint` | 2 | — |
| `Mathlib.Analysis.InnerProductSpace.Basic` | 6 | — |
| `Mathlib.Analysis.InnerProductSpace.Calculus` | 3 | — |
| `Mathlib.Analysis.InnerProductSpace.LinearMap` | 1 | — |
| `Mathlib.Analysis.InnerProductSpace.PiL2` | 5 | — |
| `Mathlib.Analysis.InnerProductSpace.Positive` | 1 | — |
| `Mathlib.Analysis.InnerProductSpace.ProdL2` | 1 | — |
| `Mathlib.Analysis.InnerProductSpace.Projection.Basic` | 2 | — |
| `Mathlib.Analysis.InnerProductSpace.Projection.Submodule` | 2 | — |
| `Mathlib.Analysis.InnerProductSpace.l2Space` | 1 | — |
| `Mathlib.Analysis.Normed.Group.Basic` | 1 | — |
| `Mathlib.Analysis.Normed.Group.Bounded` | 1 | — |
| `Mathlib.Analysis.Normed.Group.FunctionSeries` | 2 | — |
| `Mathlib.Analysis.Normed.Lp.SmoothApprox` | 1 | — |
| `Mathlib.Analysis.Normed.Lp.lpSpace` | 1 | — |
| `Mathlib.Analysis.Normed.Module.Basic` | 1 | — |
| `Mathlib.Analysis.Normed.Module.Convex` | 1 | — |
| `Mathlib.Analysis.Normed.Module.FiniteDimension` | 1 | — |
| `Mathlib.Analysis.Normed.Operator.Banach` | 2 | — |
| `Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension` | 1 | — |
| `Mathlib.Analysis.Normed.Ring.InfiniteSum` | 1 | — |
| `Mathlib.Analysis.ODE.ExistUnique` | 1 | — |
| `Mathlib.Analysis.ODE.Gronwall` | 2 | — |
| `Mathlib.Analysis.ODE.PicardLindelof` | 1 | — |
| `Mathlib.Analysis.PSeries` | 2 | — |
| `Mathlib.Analysis.Real.Pi.Bounds` | 0 | `!=!` `PriorityIdentities.FouriermanLattice`, `!=!` `Spine.Bridges.EuclideanSobolev`, `!=!` `Spine.Bridges.SobolevProduct`, `!=!` `Spine.Bridges.WR05C_L5_TRACE_Native` |
| `Mathlib.Analysis.Real.Sqrt` | 1 | `!=!` `QFA.Endpoints.Restart.HilbertTrace` |
| `Mathlib.Analysis.SpecialFunctions.Complex.Log` | 1 | — |
| `Mathlib.Analysis.SpecialFunctions.Exp` | 1 | — |
| `Mathlib.Analysis.SpecialFunctions.ExpDeriv` | 7 | — |
| `Mathlib.Analysis.SpecialFunctions.Exponential` | 2 | — |
| `Mathlib.Analysis.SpecialFunctions.Gamma.Beta` | 1 | — |
| `Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform` | 1 | — |
| `Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral` | 2 | — |
| `Mathlib.Analysis.SpecialFunctions.Integrability.Basic` | 1 | — |
| `Mathlib.Analysis.SpecialFunctions.Integrals.Basic` | 4 | — |
| `Mathlib.Analysis.SpecialFunctions.JapaneseBracket` | 1 | — |
| `Mathlib.Analysis.SpecialFunctions.NonIntegrable` | 1 | — |
| `Mathlib.Analysis.SpecialFunctions.Pow.Continuity` | 1 | — |
| `Mathlib.Analysis.SpecialFunctions.Pow.NNReal` | 1 | — |
| `Mathlib.Analysis.SpecialFunctions.Pow.Real` | 4 | — |
| `Mathlib.Analysis.SpecialFunctions.SmoothTransition` | 1 | — |
| `Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic` | 3 | — |
| `Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds` | 2 | — |
| `Mathlib.Analysis.SpecificLimits.Basic` | 3 | — |
| `Mathlib.Analysis.SumIntegralComparisons` | 1 | — |
| `Mathlib.Data.Fin.Tuple.Sort` | 0 | `!=!` `PriorityIdentities.H1SectorPartition` |
| `Mathlib.Data.Fintype.Perm` | 1 | — |
| `Mathlib.Data.Pi.Interval` | 1 | — |
| `Mathlib.Data.Real.Basic` | 2 | — |
| `Mathlib.Data.Set.Basic` | 1 | — |
| `Mathlib.Data.Set.BooleanAlgebra` | 0 | `!=!` `StrongMeasuremanWindowSets` |
| `Mathlib.Dynamics.Ergodic.MeasurePreserving` | 2 | — |
| `Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct` | 1 | — |
| `Mathlib.LinearAlgebra.CrossProduct` | 1 | — |
| `Mathlib.LinearAlgebra.Multilinear.FiniteDimensional` | 1 | — |
| `Mathlib.MeasureTheory.Constructions.BorelSpace.Order` | 2 | — |
| `Mathlib.MeasureTheory.Constructions.Polish.Basic` | 3 | — |
| `Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable` | 1 | — |
| `Mathlib.MeasureTheory.Function.ConvergenceInDistribution` | 1 | — |
| `Mathlib.MeasureTheory.Function.ConvergenceInMeasure` | 8 | — |
| `Mathlib.MeasureTheory.Function.Holder` | 8 | — |
| `Mathlib.MeasureTheory.Function.L2Space` | 15 | — |
| `Mathlib.MeasureTheory.Function.LocallyIntegrable` | 1 | — |
| `Mathlib.MeasureTheory.Function.LpSeminorm.Basic` | 3 | — |
| `Mathlib.MeasureTheory.Function.LpSeminorm.Indicator` | 2 | — |
| `Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm` | 3 | — |
| `Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions` | 2 | — |
| `Mathlib.MeasureTheory.Function.LpSpace.Indicator` | 2 | — |
| `Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum` | 1 | — |
| `Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic` | 1 | — |
| `Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner` | 1 | — |
| `Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas` | 1 | — |
| `Mathlib.MeasureTheory.Group.IntegralConvolution` | 1 | — |
| `Mathlib.MeasureTheory.Integral.Bochner.Basic` | 1 | — |
| `Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap` | 2 | — |
| `Mathlib.MeasureTheory.Integral.Bochner.Set` | 5 | — |
| `Mathlib.MeasureTheory.Integral.Bochner.SumMeasure` | 3 | — |
| `Mathlib.MeasureTheory.Integral.DivergenceTheorem` | 1 | — |
| `Mathlib.MeasureTheory.Integral.DominatedConvergence` | 7 | — |
| `Mathlib.MeasureTheory.Integral.IntegralEqImproper` | 2 | — |
| `Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun` | 5 | — |
| `Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic` | 3 | — |
| `Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus` | 2 | — |
| `Mathlib.MeasureTheory.Integral.Lebesgue.Add` | 4 | — |
| `Mathlib.MeasureTheory.Integral.Lebesgue.Basic` | 1 | — |
| `Mathlib.MeasureTheory.Integral.Lebesgue.Countable` | 2 | — |
| `Mathlib.MeasureTheory.Integral.Lebesgue.Markov` | 0 | `!=!` `StrongMeasuremanCertificateProbability` |
| `Mathlib.MeasureTheory.Integral.MeanInequalities` | 3 | — |
| `Mathlib.MeasureTheory.Integral.Pi` | 1 | — |
| `Mathlib.MeasureTheory.Integral.Prod` | 3 | — |
| `Mathlib.MeasureTheory.Measure.Count` | 1 | — |
| `Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace` | 3 | — |
| `Mathlib.MeasureTheory.Measure.Lebesgue.Basic` | 6 | — |
| `Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls` | 3 | — |
| `Mathlib.MeasureTheory.Measure.Map` | 1 | — |
| `Mathlib.MeasureTheory.Measure.NullMeasurable` | 1 | — |
| `Mathlib.MeasureTheory.Measure.OpenPos` | 2 | — |
| `Mathlib.MeasureTheory.Measure.Prod` | 2 | — |
| `Mathlib.MeasureTheory.Measure.Real` | 2 | — |
| `Mathlib.MeasureTheory.Measure.Restrict` | 3 | — |
| `Mathlib.MeasureTheory.Measure.SeparableMeasure` | 1 | — |
| `Mathlib.MeasureTheory.Measure.Support` | 1 | — |
| `Mathlib.MeasureTheory.Measure.Typeclasses.Probability` | 3 | — |
| `Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable` | 1 | — |
| `Mathlib.Order.SetNotation` | 1 | — |
| `Mathlib.Probability.Distributions.Gaussian.Basic` | 1 | — |
| `Mathlib.Probability.Distributions.Gaussian.Real` | 3 | — |
| `Mathlib.Probability.Independence.InfinitePi` | 1 | — |
| `Mathlib.Probability.Moments.Covariance` | 1 | — |
| `Mathlib.Probability.ProductMeasure` | 1 | — |
| `Mathlib.Tactic` | 15 | `!=!` `Spine.Bridges.FourierPressure` |
| `Mathlib.Tactic.Abel` | 1 | `!=!` `Spine.M01.CriticalStokes` |
| `Mathlib.Tactic.ByContra` | 0 | `!=!` `Spine.M02.CriticalAdmission` |
| `Mathlib.Tactic.FieldSimp` | 2 | `!=!` `XRegular` |
| `Mathlib.Tactic.FinCases` | 2 | `!=!` `StrongMeasuremanGaussianDecay`, `!=!` `StrongMeasuremanGaussianModes` |
| `Mathlib.Tactic.Linarith` | 10 | `!=!` `Spine.M02.CriticalAdmission`, `!=!` `StrongMeasuremanFiniteSections`, `!=!` `XRegular.Action` |
| `Mathlib.Tactic.LinearCombination` | 1 | — |
| `Mathlib.Tactic.Module` | 0 | `!=!` `Spine.Bridges.M4_3`, `!=!` `Spine.Bridges.PhysicalGraph` |
| `Mathlib.Tactic.NormNum` | 2 | — |
| `Mathlib.Tactic.Positivity` | 3 | `!=!` `Spine.M02.CriticalAdmission`, `!=!` `XRegular.Action` |
| `Mathlib.Tactic.Ring` | 10 | `!=!` `Spine.M01.CriticalStokes` |
| `Mathlib.Topology.Algebra.Group.Quotient` | 1 | — |
| `Mathlib.Topology.Algebra.InfiniteSum.ENNReal` | 2 | — |
| `Mathlib.Topology.Algebra.InfiniteSum.Order` | 1 | — |
| `Mathlib.Topology.Algebra.InfiniteSum.Real` | 1 | — |
| `Mathlib.Topology.Algebra.Module.ClosedSubmodule` | 2 | — |
| `Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic` | 1 | — |
| `Mathlib.Topology.Algebra.Support` | 1 | — |
| `Mathlib.Topology.Bases` | 1 | — |
| `Mathlib.Topology.Compactness.Compact` | 1 | — |
| `Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli` | 2 | — |
| `Mathlib.Topology.ContinuousMap.Compact` | 1 | — |
| `Mathlib.Topology.ContinuousMap.SecondCountableSpace` | 1 | — |
| `Mathlib.Topology.Instances.ENNReal.Lemmas` | 1 | — |
| `Mathlib.Topology.Instances.EReal.Lemmas` | 1 | — |
| `Mathlib.Topology.Maps.Proper.Basic` | 1 | — |
| `Mathlib.Topology.MetricSpace.Cauchy` | 1 | — |
| `Mathlib.Topology.MetricSpace.Contracting` | 0 | `!=!` `PriorityIdentities.FouriermanRestart`, `!=!` `QFASafeH1Restart.DuhamelContinuity`, `!=!` `Spine.M02.CriticalFixedPoint` |
| `Mathlib.Topology.MetricSpace.Lipschitz` | 1 | — |
| `Mathlib.Topology.MetricSpace.PiNat` | 0 | `!=!` `MeasuremanAnalyticEvents` |
| `Mathlib.Topology.MetricSpace.Pseudo.Basic` | 0 | `!=!` `QuasiFeffermanB.Endpoints.TestProjection` |
| `Mathlib.Topology.MetricSpace.Pseudo.Lemmas` | 0 | `!=!` `MethbokeAddon.FeffermanFamily.LocalBlowup`, `!=!` `QFA.Endpoints.Restart.HilbertTrace` |
| `Mathlib.Topology.Order.IntermediateValue` | 1 | — |
| `Mathlib.Topology.Order.LeftRightNhds` | 0 | `!=!` `MethbokeAddon.WeakFouriermanB.LocalFront` |
| `Mathlib.Topology.Order.ProjIcc` | 0 | `!=!` `Spine.Bridges.SpectralTrace` |
| `Mathlib.Topology.Semicontinuity.Basic` | 0 | `!=!` `StrongMeasuremanActionContinuity` |
| `Mathlib.Topology.Separation.Hausdorff` | 1 | `!=!` `SingularClosure.PeriodicFourierInjective` |
| `Mathlib.Topology.Sequences` | 0 | `!=!` `MethbokeAddon.FeffermanFamily.LocalBlowup`, `!=!` `SingularClosure.CountableCompactExtraction`, `!=!` `SingularClosure.SobolevArzelaAscoli`, `!=!` `Spine.Bridges.M4_5` |
| `Mathlib.Topology.UniformSpace.CompactConvergence` | 0 | `!=!` `MeasuremanSmoothFields`, `!=!` `StrongMeasuremanSynthesis` |
| `Mathlib.Topology.UniformSpace.UniformConvergence` | 0 | `!=!` `QuasiFeffermanB.EnergyWeakContinuity` |
