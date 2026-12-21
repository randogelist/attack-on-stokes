-- Adapted for the Lean 4.33.0 and Mathlib source port.
-- QQRH adaptation. Import the selected arithmetic dependencies directly.
import Mathlib.Algebra.AddConstMap.Basic
import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Category.AlgCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
import Mathlib.Algebra.Category.ModuleCat.ExteriorPower
import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Submodule
import Mathlib.Algebra.Category.Ring.Topology
import Mathlib.Algebra.Category.Semigrp.Basic
import Mathlib.Algebra.CharP.MixedCharZero
import Mathlib.Algebra.Colimit.Ring
import Mathlib.Algebra.CubicDiscriminant
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Free
import Mathlib.Algebra.FreeMonoid.Count
import Mathlib.Algebra.Group.Action.Option
import Mathlib.Algebra.Group.Action.Pointwise.Set.Finite
import Mathlib.Algebra.Group.Action.Sigma
import Mathlib.Algebra.Group.Action.Sum
import Mathlib.Algebra.Group.Ideal
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Group.Pointwise.Finset.Interval
import Mathlib.Algebra.Group.Submonoid.Saturation
import Mathlib.Algebra.Group.Translate
import Mathlib.Algebra.GroupWithZero.Action.Faithful
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
import Mathlib.Algebra.GroupWithZero.ProdHom
import Mathlib.Algebra.HierarchyDesign
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.Embedding.Connect
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.Factorizations.CM5a
import Mathlib.Algebra.Homology.GrothendieckAbelian
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.Algebra.Lie.Derivation.Basic
import Mathlib.Algebra.Lie.Extension
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.Algebra.LieRinehartAlgebra.Subalgebra
import Mathlib.Algebra.LinearRecurrence
import Mathlib.Algebra.Module.Bimodule
import Mathlib.Algebra.Module.GradedModule
import Mathlib.Algebra.Module.LinearMap.FiniteRange
import Mathlib.Algebra.Module.LinearMap.Index
import Mathlib.Algebra.Module.LinearMap.Polynomial
import Mathlib.Algebra.Module.Presentation.Finite
import Mathlib.Algebra.Module.Presentation.RestrictScalars
import Mathlib.Algebra.Module.Torsion.PrimaryComponent
import Mathlib.Algebra.Module.Torsion.Prod
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Group.Action.End
import Mathlib.Algebra.Order.Group.Cone
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Interval.Set.SuccPred
import Mathlib.Algebra.Order.Module.Archimedean
import Mathlib.Algebra.Order.Monoid.Unbundled.Units
import Mathlib.Algebra.Order.Quantale
import Mathlib.Algebra.Order.Ring.Ordering.Basic
import Mathlib.Algebra.Order.Ring.StandardPart
import Mathlib.Algebra.Order.UpperLower
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.Module.FiniteDimensional
import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
import Mathlib.Algebra.Regular.Pi
import Mathlib.Algebra.Regular.Prod
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.CentroidHom
import Mathlib.Algebra.Ring.Subring.IntPolynomial
import Mathlib.Algebra.Ring.WithZero
import Mathlib.Algebra.RingQuot
import Mathlib.Algebra.SkewMonoidAlgebra.Lift
import Mathlib.Algebra.Star.Free
import Mathlib.Algebra.Star.Subsemiring
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.Algebra.Tropical.Basic
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Birational.Birational
import Mathlib.AlgebraicGeometry.Birational.Composition
import Mathlib.AlgebraicGeometry.ColimitsOver
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.AlgebraicGeometry.PointsPi
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.Sites.ElladicCohomology
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.ModelCategory.PathObject
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.AperiodicOrder.Delone.Basic
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unitary
import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Multiplier
import Mathlib.Analysis.CStarAlgebra.Unitary.Maps
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LineDeriv.QuadraticMap
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.Analysis.Calculus.TangentCone.Seq
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.UnitDisc.Basic
import Mathlib.Analysis.ConstantSpeed
import Mathlib.Analysis.Convex.Cone.Dual
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.InnerProductSpace.ExteriorPower
import Mathlib.Analysis.InnerProductSpace.Harmonic.HarmonicContOnCl
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.InnerProductSpace.Semisimple
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
import Mathlib.Analysis.Meromorphic.FactorizedRational
import Mathlib.Analysis.Meromorphic.LogDeriv
import Mathlib.Analysis.Meromorphic.RCLike
import Mathlib.Analysis.Normed.Affine.ContinuousAffineMap
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Algebra.TrivSqZeroExt
import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.Analysis.Normed.Group.SemiNormedGrp
import Mathlib.Analysis.Normed.Module.Complemented
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.Normed.Module.MStructure
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Polynomial.Fourier
import Mathlib.Analysis.Polynomial.Norm
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.SpecialFunctions.CompareExp
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ModuleEmbedding.Opposite
import Mathlib.CategoryTheory.Abelian.Preradical.Radical
import Mathlib.CategoryTheory.Abelian.Pseudoelements
import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
import Mathlib.CategoryTheory.Action
import Mathlib.CategoryTheory.Action.Continuous
import Mathlib.CategoryTheory.Category.KleisliCat
import Mathlib.CategoryTheory.Category.ReflQuiv
import Mathlib.CategoryTheory.ConnectedComponents
import Mathlib.CategoryTheory.Core
import Mathlib.CategoryTheory.Discrete.SumsProducts
import Mathlib.CategoryTheory.Endofunctor.Algebra
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
import Mathlib.CategoryTheory.GradedObject.Monoidal
import Mathlib.CategoryTheory.IsoCat
import Mathlib.CategoryTheory.Limits.Final.Type
import Mathlib.CategoryTheory.Limits.FormalCoproducts.Cech
import Mathlib.CategoryTheory.Limits.Indization.IndObject
import Mathlib.CategoryTheory.Limits.Preserves.BifunctorCokernel
import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.CatCospanTransform
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.ChosenPullback
import Mathlib.CategoryTheory.Limits.Shapes.Reflexive
import Mathlib.CategoryTheory.Limits.Types.End
import Mathlib.CategoryTheory.Limits.Types.Multicoequalizer
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.Limits.WeakLimits.WeakPullbacks
import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Constructor
import Mathlib.CategoryTheory.Monoidal.Cartesian.Cat
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.CategoryTheory.Monoidal.Cartesian.Normal
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
import Mathlib.CategoryTheory.Monoidal.OfHasFiniteProducts
import Mathlib.CategoryTheory.Monoidal.Ring
import Mathlib.CategoryTheory.Monoidal.Skeleton
import Mathlib.CategoryTheory.MorphismProperty.Representable
import Mathlib.CategoryTheory.Preadditive.FreydCategory.RightFreyd
import Mathlib.CategoryTheory.Preadditive.OfBiproducts
import Mathlib.CategoryTheory.Presentable.ColimitPresentation
import Mathlib.CategoryTheory.Shift.Twist
import Mathlib.CategoryTheory.Sites.Coherent.CoherentSheaves
import Mathlib.CategoryTheory.Sites.Coherent.ExtensiveSheaves
import Mathlib.CategoryTheory.Sites.Coherent.RegularSheaves
import Mathlib.CategoryTheory.Sites.DenseSubsite.OneHypercoverDense
import Mathlib.CategoryTheory.Sites.Descent.Precoverage
import Mathlib.CategoryTheory.Sites.LocalSite
import Mathlib.CategoryTheory.Sites.Monoidal
import Mathlib.CategoryTheory.Sites.NonabelianCohomology.H1
import Mathlib.CategoryTheory.Sites.Types
import Mathlib.CategoryTheory.Subfunctor.Finite
import Mathlib.CategoryTheory.Subfunctor.SubmonoidFunctor
import Mathlib.CategoryTheory.Subfunctor.Subobject
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.Quiver.Covering
import Mathlib.Combinatorics.Quiver.Path.Weight
import Mathlib.Data.Analysis.Topology
import Mathlib.Data.DFinsupp.Multiset
import Mathlib.Data.ENat.BigOperators
import Mathlib.Data.Erased
import Mathlib.Data.FP.Basic
import Mathlib.Data.Fin.Pigeonhole
import Mathlib.Data.FinEnum
import Mathlib.Data.Finset.CastCard
import Mathlib.Data.Finset.PImage
import Mathlib.Data.Finset.PiInduction
import Mathlib.Data.Finset.Slice
import Mathlib.Data.Finsupp.Notation
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Holor
import Mathlib.Data.Int.Order.Lemmas
import Mathlib.Data.List.AList
import Mathlib.Data.List.Intervals
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.DMatrix
import Mathlib.Data.NNRat.BigOperators
import Mathlib.Data.NNRat.Lemmas
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.GCD.Prime
import Mathlib.Data.PFunctor.Univariate.M
import Mathlib.Data.PNat.Factors
import Mathlib.Data.PNat.Find
import Mathlib.Data.QPF.Multivariate.Constructions.Sigma
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Set.SMulAntidiagonal
import Mathlib.Data.Sigma.Order
import Mathlib.Data.Sym.NatCard
import Mathlib.Data.UInt
import Mathlib.Data.Vector3
import Mathlib.Data.ZMod.Factorial
import Mathlib.Dynamics.Flow
import Mathlib.Dynamics.Newton
import Mathlib.FieldTheory.AbelRuffini
import Mathlib.FieldTheory.CardinalEmb
import Mathlib.FieldTheory.Differential.Basic
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IntermediateField.ExtendRight
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.IsPerfectClosure
import Mathlib.FieldTheory.Isaacs
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.Minpoly.ConjRootClass
import Mathlib.FieldTheory.NormalizedTrace
import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.Geometry.Convex.Cone.Face.Basic
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Geometry.Group.Growth.LinearLowerBound
import Mathlib.Geometry.Manifold.Complex
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Polygon.Basic
import Mathlib.GroupTheory.Generators
import Mathlib.GroupTheory.GroupAction.Period
import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
import Mathlib.GroupTheory.GroupExtension.Defs
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.GroupTheory.IsSubnormal
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.GroupTheory.Perm.Subgroup
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.PushoutI
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Lean.Meta.Tactic.Rewrite
import Mathlib.LinearAlgebra.AffineSpace.Matrix
import Mathlib.LinearAlgebra.BilinearForm.Isometry
import Mathlib.LinearAlgebra.CliffordAlgebra.Equivs
import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.LinearAlgebra.Matrix.Unique
import Mathlib.LinearAlgebra.Matrix.WithConv
import Mathlib.LinearAlgebra.Matrix.ZMatrix
import Mathlib.LinearAlgebra.PiTensorProduct.Dual
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.Projectivization.Constructions
import Mathlib.LinearAlgebra.Projectivization.Subspace
import Mathlib.LinearAlgebra.QuadraticForm.Basis
import Mathlib.LinearAlgebra.QuadraticForm.Radical
import Mathlib.LinearAlgebra.QuadraticForm.TensorProduct.Isometries
import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.LinearAlgebra.Span.TensorProduct
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.TensorAlgebra.Grading
import Mathlib.LinearAlgebra.TensorProduct.Graded.Internal
import Mathlib.MeasureTheory.Category.MeasCat
import Mathlib.MeasureTheory.Constructions.ClosedCompactCylinders
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Function.Piecewise
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Haar.Disintegration
import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import Mathlib.MeasureTheory.Measure.Haar.Extension
import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.SubFinite
import Mathlib.MeasureTheory.Measure.Typeclasses.ZeroOne
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.VectorMeasure.Prod
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
import Mathlib.NumberTheory.ArithmeticFunction.Carmichael
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.FunctionField
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.HeckeRing.Defs
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.ZetaZeros
import Mathlib.NumberTheory.LegendreSymbol.Complex
import Mathlib.NumberTheory.LegendreSymbol.GaussEisensteinLemmas
import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.NumberTheory.ModularForms.Delta
import Mathlib.NumberTheory.ModularForms.Derivative
import Mathlib.NumberTheory.ModularForms.DimensionFormulas.LevelOne
import Mathlib.NumberTheory.ModularForms.JacobiTheta.Manifold
import Mathlib.NumberTheory.ModularForms.LFunction
import Mathlib.NumberTheory.ModularForms.LevelOne
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.NumberTheory.ModularForms.NormTrace
import Mathlib.NumberTheory.ModularForms.ProperlyDiscontinuous
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Niven
import Mathlib.NumberTheory.NumberField.AdeleRing
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.Completion.Ramification
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import Mathlib.NumberTheory.NumberField.Cyclotomic.Three
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.NumberField.DirichletDensity
import Mathlib.NumberTheory.NumberField.ExistsRamified
import Mathlib.NumberTheory.NumberField.FinitePlaces
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Completion
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.AddChar
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.Measure.Topology
import Mathlib.NumberTheory.Padics.ValuativeRel
import Mathlib.NumberTheory.RamificationInertia.Basic
import Mathlib.NumberTheory.RamificationInertia.HilbertTheory
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Order.Category.Frm
import Mathlib.Order.Comparable
import Mathlib.Order.CompleteLattice.SetLike
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.CountableSupClosed
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Irreducible
import Mathlib.Order.Partition.Basic
import Mathlib.Order.PrimeIdeal
import Mathlib.Order.Radical
import Mathlib.Order.Types.Arithmetic
import Mathlib.Order.WithBotTop
import Mathlib.Probability.Distributions.Cauchy
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Coinduced
import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RepresentationTheory.Tannaka
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.Algebraic.Denominator
import Mathlib.RingTheory.ClassGroup
import Mathlib.RingTheory.ClassGroup.ExtendedHom
import Mathlib.RingTheory.Coalgebra.CoassocSimps
import Mathlib.RingTheory.DedekindDomain.GaussLemma
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.DedekindDomain.SelmerGroup
import Mathlib.RingTheory.DividedPowerAlgebra.Init
import Mathlib.RingTheory.DividedPowers.DPMorphism
import Mathlib.RingTheory.DividedPowers.Padic
import Mathlib.RingTheory.Etale.Finite
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Finiteness.Nilpotent
import Mathlib.RingTheory.FormalGroup.Basic
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Subsemiring
import Mathlib.RingTheory.GradedAlgebra.Noetherian
import Mathlib.RingTheory.GradedAlgebra.TensorProduct
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.HopfAlgebra.GroupLike
import Mathlib.RingTheory.Ideal.Finsupp
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.NatInt
import Mathlib.RingTheory.Invariant.Profinite
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.LocalRing.Pullback
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Mathlib.RingTheory.Radical.Basic
import Mathlib.RingTheory.Regular.Category
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.RingInvo
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
import Mathlib.RingTheory.UniqueFactorizationDomain.Moebius
import Mathlib.RingTheory.Valuation.AlgebraInstances
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.Valuation.FiniteField
import Mathlib.RingTheory.Valuation.IsTrivialOn
import Mathlib.RingTheory.Valuation.Minpoly
import Mathlib.RingTheory.Valuation.Quotient
import Mathlib.RingTheory.Valuation.RamificationGroup
import Mathlib.RingTheory.Valuation.ValuativeRel.Trivial
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.RingTheory.WittVector.Isocrystal
import Mathlib.SetTheory.Cardinal.Free
import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.Tactic.Cases
import Mathlib.Tactic.CategoryTheory.Coherence
import Mathlib.Tactic.Change
import Mathlib.Tactic.Clean
import Mathlib.Tactic.ComputeAsymptotics.Multiseries.Basic
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Generalize
import Mathlib.Tactic.Linarith.NNRealPreprocessor
import Mathlib.Tactic.Linarith.Oracle.FourierMotzkin
import Mathlib.Tactic.LinearCombinationPrime
import Mathlib.Tactic.Monotonicity.Basic
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormDet
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.PowMod
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.Replace
import Mathlib.Tactic.Sat.FromLRAT
import Mathlib.Tactic.Simproc.Divisors
import Mathlib.Tactic.Simproc.Factors
import Mathlib.Tactic.Simproc.FinsetInterval
import Mathlib.Tactic.Simproc.VecPerm
import Mathlib.Tactic.Widget.StringDiagram
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.DiscreteConvolution
import Mathlib.Topology.Algebra.IntermediateField
import Mathlib.Topology.Algebra.IsOpenUnits
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Topology.Algebra.Module.IsWeak
import Mathlib.Topology.Algebra.Module.Spaces.CompactConvergenceCLM
import Mathlib.Topology.Algebra.Module.TransferInstance
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.PontryaginDual
import Mathlib.Topology.Algebra.ProperConstSMul
import Mathlib.Topology.Algebra.Ring.Compact
import Mathlib.Topology.Algebra.Valued.WithZeroMulInt
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Category.CompHausLike.Limits
import Mathlib.Topology.Category.TopCat.Monoidal
import Mathlib.Topology.Category.UniformSpace
import Mathlib.Topology.Compactness.CountablyCompact
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.DiscreteQuotient
import Mathlib.Topology.ExtremallyDisconnected
import Mathlib.Topology.Germ
import Mathlib.Topology.Hom.Open
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Topology.Maps.Strict.Module
import Mathlib.Topology.MetricSpace.Similarity
import Mathlib.Topology.OmegaCompletePartialOrder
import Mathlib.Topology.Order.Hom.Basic
import Mathlib.Topology.Order.PartialSups
import Mathlib.Topology.Sets.Order
import Mathlib.Topology.Specialization
import Mathlib.Topology.UniformSpace.Path
import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap
import Mathlib.Topology.VectorBundle.FiniteDimensional
import Mathlib.Topology.VectorBundle.Hom
import Mathlib.Topology.WithTopology

/-! General lemmas of linear algebra and matrices (textbook or folklore).

This file: Instance priorities, shortcut instances, simp set-up; Mathlib matrix lemmas restated with
classical decidability. -/

/-- In Mathlib 4.33 the zero multiplicity criterion is an equivalence. -/
lemma multiplicity_eq_zero_of_not_dvd {M : Type*} [Monoid M] {a b : M} (h : ¬ a ∣ b) :
    multiplicity a b = 0 := multiplicity_eq_zero.mpr h

/-- The proposition that α is empty, that is, has no elements; a synonym for `IsEmpty α`. -/
def IsVoid := IsEmpty
@[simp 1001] lemma isEmpty_iff_isVoid α : IsEmpty α ↔ IsVoid α := .rfl
attribute [instance 20] MonTypeEquivalenceMon.monMonoid
  CommMonTypeEquivalenceCommMon.commMonCommMonoid GrpTypeEquivalenceGrp.grpGroup
  IsPurelyInseparable.isIntegral NonUnitalNonAssocSemiring.toAddCommMonoid
  IsDedekindDomain.toIsDomain SetLike.GradeZero.instCommSemiring SetLike.GradeZero.instMonoid
  SetLike.GradeZero.instSemiring SetLike.GradeZero.instRing SetLike.GradeZero.instCommRing
  SetLike.GradeZero.instCommMonoid MulSemiringAction.toDistribMulAction AddQuantale.instAddLeftMono
  AddQuantale.instAddRightMono LieAdmissibleAlgebra.toModule RightPreLieAlgebra.toModule
  LeftPreLieAlgebra.toModule LieAlgebra.toModule LieRing.toAddCommGroup
  Action.FintypeCat.instMulActionObjFiniteOf NonarchimedeanRing.toIsTopologicalRing
  NonarchimedeanAddGroup.toIsTopologicalAddGroup LieRinehartAlgebra.toIsScalarTower
  GroupConeClass.toSubmonoidClass IsAffineAddMonoid.toIsAddTorsionFree IsAffineAddMonoid.toFG
  instNontrivialOfCharZero MeasureTheory.instSFiniteOfCountable
  CategoryTheory.Limits.instHasProductsOfShapeOfHasCountableProductsOfCountable
  CategoryTheory.Limits.instHasCoproductsOfShapeOfHasCountableCoproductsOfCountable
  Torsor.toMulAction GradedMonoid.GradeZero.smul Prod.distribMulAction Prod.instStarModule
  PerfectField.ofFinite littleWedderburn BooleanRing.toRing BooleanRing.toCommRing
  FunLike.toDecidableEq
  Module.free_of_finite_type_torsion_free' IsOrderedCancelAddMonoid.toIsCancelAdd
  instIsLeftCancelAddOfAddLeftReflectLE instSMulZeroClass NonUnitalAlgSemiHomClass.toMulHomClass
  NonUnitalAlgSemiHomClass.toDistribMulActionSemiHomClass CoalgHomClass.toSemilinearMapClass
  RingHomClass.toLinearMapClassNNRat RingHomClass.toLinearMapClassRat
  SemilinearMapClass.toAddHomClass CentroidHomClass.toAddMonoidHomClass BialgHomClass.toAlgHomClass
  MonoidWithZeroHomClass.toZeroHomClass Function.locallyCompactSpace IsAlgClosure.isAlgebraic
  IsPurelyInseparable.normal Quantale.instMulRightMono Quantale.instMulLeftMono
  NonUnitalNonAssocRing.toAddCommGroup CategoryTheory.CountableCategory.countableObj
  CStarAlgebra.instPosPart AddCommMonoidWithOne.toAddCommMonoid BialgHomClass.toMonoidHomClass
  ProperSMul.toContinuousSMul LieAdmissibleRing.toNonUnitalNonAssocRing
  IsValuativeTopology.instIsTopologicalAddGroup SemilinearIsometryClass.toSemilinearMapClass
  AlexandrovDiscrete.toLocallyCompactSpace Valuation.HasExtension.instIsScalarTower_valuationSubring
  OreLocalization.instDistribMulActionOfIsScalarTower Pi.starRing'
  CompletePartialOrder.toPartialOrder Valued.toUniformSpace TotallySeparatedSpace.t2Space
  Lean.Grind.OrderedRing.instIsCharPOfNatNatOfLawfulOrderLT Prod.continuousSMul Prod.isCentralScalar
  Prod.distribSMul Prod.smulZeroClass Prod.continuousConstSMul
  IsSemitopologicalSemiring.toContinuousAdd IsSemitopologicalSemiring.toSeparatelyContinuousMul
  CategoryTheory.Limits.hasColimitsOfShape_discrete Algebra.IsAlgebraic.isIntegral
attribute [instance 1100] MonoidHomClass.toMulHomClass RingHomClass.toAddMonoidHomClass
attribute [instance 900] DivisionRing.toRing AddMonoidWithOne.toAddMonoid AddGroupWithOne.toAddGroup
attribute [instance high] Pi.locallyCompactSpace_of_finite Pi.borelSpace
  AddEquivClass.instAddMonoidHomClass secondCountableTopologyEither_of_left
instance : SecondCountableTopology ℂ := inferInstance
instance {n} [Fintype n] : BorelSpace (n → ℂ) := inferInstance
instance {n} [Fintype n] : SecondCountableTopology (n → ℂ) := inferInstance
instance {n R} [Ring R] [Fintype n] [DecidableEq n] :
  Lean.Grind.IsCharP (Matrix n n R) (ringChar (Matrix n n R)) := inferInstance
variable {G A M} [Group G] (H : Subgroup G) [Semiring A] [AddCommMonoid M] [Module A M]
/-- The type of elements of a submodule S of a module M over a semiring A. -/
abbrev SubmoduleElem (S : Submodule A M) := ↥S
instance : CoeSort (Submodule A M) (Type _) := ⟨SubmoduleElem⟩
@[to_additive] instance : MulOneClass H := inferInstance
@[to_additive] instance : Monoid H := inferInstance
@[to_additive] instance : DivisionMonoid H := inferInstance
-- Equality is classical: every proposition is decidable (by choice), and the instances that compute
-- equality on the types used as index sets rank below, so that each index set has one instance.
-- `open Calc` brings eight of these computing instances back.
attribute [instance low] Classical.propDecidable
attribute [instance 101] Classical.decEq
attribute [instance 20] instDecidableEqSum instDecidableEqProd instDecidableEqPUnit FinEnum.decEq
  instDecidableEqFin instDecidableEqSigma Sigma.instDecidableEqSigma Subtype.instDecidableEq
  instDecidableEqEmpty Fintype.decidablePiFintype LinearOrder.toDecidableEq ZMod.decidableEq
  Matrix.decidableEq
scoped[Calc] attribute [instance] instDecidableEqSum instDecidableEqProd instDecidableEqPUnit
  instDecidableEqFin Sigma.instDecidableEqSigma Subtype.instDecidableEq Fintype.decidablePiFintype
  ZMod.decidableEq
scoped[Fint] attribute [instance low] Fintype.ofFinite
-- erases these simp lemmas for every importer; the lemmas are only named in order to be erased
set_option warning.simp.varHead false in
attribute [simp ←, simp] Matrix.conjTranspose_eq_transpose_of_trivial MonoidHom.CompTriple.comp_eq
  LinearMap.identityMapOfZeroModuleIsZero LowerAdjoint.closure_le_closed_iff_le smul_left_cancel_iff
  PartialOrder.mkOfAddGroupCone_le_iff mul_cancel_left_mem_nonZeroDivisors IsAddKleinFour.card_four'
  MeasureTheory.lintegral_of_isEmpty PartialOrder.mkOfGroupCone_le_iff Nat.card_eq_zero_of_infinite
  IsRegular.smul_eq_zero_iff_right
  Unitary.star_mul_self_of_mem Representation.isTrivial_def inv_mul_cancel_of_invertible bot_eq_one'
  EmbeddingLike.map_eq_one_iff Submodule.smul_coe_torsionBy Valuation.IsUniformizer.val star_trivial
  SetLike.GradeZero.coe_ofNat Associates.coe_unit_eq_one inv_mul_cancel_comm_assoc nsmul_eq_zero_iff
  SetLike.GradeZero.coe_mul RingHomCompTriple.comp_eq Finset.Ioc_eq_empty_of_le Finset.univ_eq_empty
  IsRegular.smul_right_inj IsAddKleinFour.card_four RootPairing.indexNeg_neg BooleanRing.mul_add_mul
  Submodule.smul_mem_iff' IsKleinFour.card_four' Nat.sub_eq_zero_of_le IsUnit.inv_mul_cancel
  IsUnit.mul_inv_cancel GroupWithZero.dvd_iff Ring.inverse_non_unit ciSup_of_not_bddAbove tsum_empty
  inv_mul_cancel_comm mul_inv_cancel_comm Set.iInter_of_empty CharP.cast_eq_zero IsEmpty.exists_iff
  IsMin.finsetIio_eq Set.Icc_eq_empty RCLike.star_def map_one_eq_zero inf_of_le_right inf_of_le_left
  FunLike.coe_mul Nat.card_unique map_inv_eq_map map_neg_eq_map nhds_discrete smul_left_inj norm_map
  RKHS.coe_smul tsum_comp_neg Nat.sub_self conj_trivial bot_eq_zero'
attribute [simp] ZMod.natCast_self Finset.prod_mul_distrib Finset.sum_add_distrib
  MeasureTheory.integral_const_mul Matrix.mulVec_diagonal Matrix.mul_inv_rev
  MeasureTheory.integral_mul_const Ideal.map_span Complex.norm_exp Set.range_subset_iff
  Nat.factorial_ne_zero finrank_real_of_complex Subgroup.mem_subgroupOf Matrix.sub_mulVec
  Matrix.add_mulVec Matrix.blockTriangular_diagonal Matrix.mulVec_smul Matrix.smul_mulVec
  Module.finrank_pi_fintype Matrix.mulVec_add Pi.single_apply sub_eq_zero
  Subgroup.index_ne_zero_of_finite
-- directions of library equivalences, for dot notation; the adjoint of a matrix
alias ⟨_, Function.Injective.of_ker⟩ := injective_iff_map_eq_zero
alias ⟨_, Function.Bijective.of_existsUnique⟩ := Function.bijective_iff_existsUnique
alias ⟨IsCompact.compactSpace, _⟩ := isCompact_iff_compactSpace
alias ⟨_, Continuous.of_at⟩ := continuous_iff_continuousAt
alias ⟨_, Filter.Eventually.all⟩ := Filter.eventually_all
alias ⟨_, CharP.of_eq_zero⟩ := CharP.charP_iff_prime_eq_zero
open Matrix in lemma star_mulVec_dotProduct {m n} [Fintype m] [Fintype n] [StarRing A] (B : Matrix m
  n A) x y : star (B *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ Bᴴ *ᵥ y := by rw [star_mulVec, dotProduct_mulVec]
-- Mathlib states these lemmas with the computing instance; here they are for the classical one.
attribute [simp ←, simp] Matrix.fromBlocks_one
open Matrix Kronecker
variable {m n R : Type*}
@[simp] lemma diagonal_classical {i} [Zero R] d : @diagonal n R i _ d = diagonal d := by congr!
@[simp] lemma one_classical {i} [Zero R] [One R] :
  @OfNat.ofNat _ 1 (@One.toOfNat1 _ (@one n R i _ _)) = 1 := by congr!
@[simp] lemma fromBlocks_one' [Zero R] [One R] :
  fromBlocks 1 0 0 1 = (1 : Matrix (m ⊕ n) (m ⊕ n) R) := by simp [← ext_iff, one_apply]
variable [CommRing R] [Fintype m] [Fintype n] (A : Matrix m m R) (D : Matrix n n R)
@[simp] lemma det_classical {i} : @det m i _ R _ A = A.det := by congr
@[simp] lemma det_fromBlocks_zero₁₂' C : (fromBlocks A 0 C D).det = A.det * D.det := by
  convert A.det_fromBlocks_zero₁₂ ..
@[simp] lemma det_fromBlocks_zero₂₁' B : (fromBlocks A B 0 D).det = A.det * D.det := by
  convert A.det_fromBlocks_zero₂₁ ..
@[simp] lemma det_fromBlocks_one₁₁' (B : Matrix m n R) C : (fromBlocks 1 B C D).det =
  (D - C * B).det := by convert B.det_fromBlocks_one₁₁ ..
@[simp] lemma det_fromBlocks_one₂₂' (B : Matrix m n R) C : (fromBlocks A B C 1).det =
  (A - B * C).det := by convert A.det_fromBlocks_one₂₂ ..
@[simp] lemma charpoly_fromBlocks_zero₂₁' B : (fromBlocks A B 0 D).charpoly =
  A.charpoly * D.charpoly := by convert A.charpoly_fromBlocks_zero₂₁ ..
lemma inv_fromBlocks_zero₂₁_of_isUnit_iff' B (h : IsUnit A ↔ IsUnit D) : (fromBlocks A B 0 D)⁻¹ =
  fromBlocks A⁻¹ (-(A⁻¹ * B * D⁻¹)) 0 D⁻¹ := by convert A.inv_fromBlocks_zero₂₁_of_isUnit_iff B D h
lemma det_kronecker' : (A ⊗ₖ D).det = A.det ^ Fintype.card n * D.det ^ Fintype.card m := by
  convert A.det_kronecker D
lemma twoBlockTriangular_det₀ p [DecidablePred p] (h : ∀ i, ¬p i → ∀ j, p j → A i j = 0) :
    A.det = (A.toSquareBlockProp p).det * (A.toSquareBlockProp (¬p ·)).det := by
  convert A.twoBlockTriangular_det p h
variable {A D}
@[simp] lemma isUnit_fromBlocks_zero₂₁' {B} : IsUnit (fromBlocks A B 0 D) ↔ IsUnit A ∧ IsUnit D :=
  by convert Matrix.isUnit_fromBlocks_zero₂₁
@[simp] lemma isUnit_fromBlocks_zero₁₂' {C} : IsUnit (fromBlocks A 0 C D) ↔ IsUnit A ∧ IsUnit D :=
  by convert Matrix.isUnit_fromBlocks_zero₁₂
variable {k : ℕ} (A : Matrix (Fin k.succ) (Fin k.succ) R)
lemma det_succ_row' i : A.det = ∑ j, (-1) ^ (i.1 + j.1) * A i j *
  (A.submatrix i.succAbove j.succAbove).det := by convert A.det_succ_row i
lemma det_succ_column' j : A.det = ∑ i, (-1) ^ (i.1 + j.1) * A i j *
  (A.submatrix i.succAbove j.succAbove).det := by convert A.det_succ_column j
lemma det_succ_row_zero' : A.det = ∑ j, (-1) ^ j.1 * A 0 j *
  (A.submatrix .succ j.succAbove).det := by convert A.det_succ_row_zero
lemma det_succ_column_zero' : A.det = ∑ i, (-1) ^ i.1 * A i 0 *
  (A.submatrix i.succAbove .succ).det := by convert A.det_succ_column_zero
lemma adjugate_fin_succ_eq_det_submatrix' i j : A.adjugate i j = (-1) ^ (j.1 + i) * (A.submatrix
  j.succAbove i.succAbove).det := by convert A.adjugate_fin_succ_eq_det_submatrix ..
lemma det_vandermonde_ne_zero_iff' [IsDomain R] {v : Fin k → R} : (vandermonde v).det ≠ 0 ↔
  v.Injective := by convert Matrix.det_vandermonde_ne_zero_iff (v := v)

