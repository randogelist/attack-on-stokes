import ModifiedNSEPhysicalUnionChecks
import ModifiedNSEMonsterChecks
import ModifiedNSEViscosityUnionChecks
import ModifiedNSE

/-! Type checks for the public targets, using the two upstream datum contracts. -/

set_option autoImplicit false

open SingularClosure ModifiedNSE MethbokeAddon
open scoped ENNReal BigOperators

example (a : Emperor.SmoothField) :
    Summable (CInfSmall.sobolevTerm (1 / 2) (NativeAssembly.onTorus a.val)) :=
  NativeAssembly.criticalTerms_summable a.val a.property

example (a : Emperor.SmoothField) :
    CInfSmall.criticalNorm (NativeAssembly.onTorus a.val) ^ 2 =
      (QuasiFeffermanB.physicalHalfEnergy a.val).toReal :=
  NativeAssembly.criticalNorm_sq_eq_halfEnergy a.val a.property

example (ν : ℝ) (hν : 0 < ν) :
    EhrenfestObstruction.NSE_B ν ↔
      ∀ a : Field, SmoothSigmaZero a → NativeAssembly.TorusFourierFinite ν a :=
  NativeAssembly.nseB_iff_torusCoverage ν hν

example (ν : ℝ) (hν : 0 < ν)
    (transfer : NSEABReduction.WholeSpaceObstruction ν ↔ NSEABReduction.PeriodicObstruction ν)
    (C3 C6 : ℝ) (endpoints : CInfSmall.AnalyticEndpoints C3 C6)
    (transport : NativeAssembly.EvolutionLift ν) :
    R3Ehrenfest.NSE_A ν ↔
      ∀ a : Field, SmoothSigmaZero a → NativeAssembly.onTorus a ∉ CInfSmall.Knu ν C3 →
        NativeAssembly.TorusFourierFinite ν a :=
  nseA_iff_remaining_torus_test ν hν transfer C3 C6 endpoints transport

example (ν : ℝ) (hν : 0 < ν) (a : Emperor.SmoothField)
    (u : Velocity) (p : Pressure) (τ : ℝ≥0∞)
    (front : WeakFouriermanB.MaximalClassicalFront ν a.val u p τ)
    (approximation : SmoothWindowApproximation ν hν a.val a.property u τ)
    (H : ℝ) (hH : 0 < H)
    (hcut : QuasiFeffermanB.cutoff (criticalL2Representative a.val) ν ≤ H) :
    Native.Regular3 ν a.val ↔
      normalizedPeak cutoffModes (canonicalCoefficients ν hν a.val a.property) ν H < ⊤ :=
  regular3_iff_normalizedPeak_of_cutoff_le ν hν a.val a.property u p τ front approximation H hH hcut

example (ν : ℝ) (hν : 0 ≤ ν) (k : Mode 3) (hk : k 0 = 0) (amplitude : ℝ) :
    (Shear.cosineTower ν k hk amplitude).finiteCharge :=
  Shear.cosineTower_finiteCharge ν hν k hk amplitude

example {d : ℕ} {ν : ℝ} (hν : 0 < ν)
    (wp : ∀ a : Euclidean.Datum d, AllDimensions.WholeSpaceInputs ν a)
    (pp : ∀ a : AllDimensions.PeriodicDatum d, AllDimensions.PeriodicInputs ν a) :
    (AllDimensions.NSE_A d ν ↔ ∀ a, Euclidean.FourierFinite (wp a).family) ∧
    (AllDimensions.NSE_B d ν ↔ ∀ a, Periodic.FourierFinite (pp a).tower) :=
  AllDimensions.modified_nse_dimension hν wp pp

example {d : ℕ} (hd : 2 ≤ d) (ν : ℝ) (hν : 0 ≤ ν) (A : ℝ) (hA : A ≠ 0) :
    ∃ (a : Coeff d) (g : PeriodicGalerkinTower ν a),
      a ≠ 0 ∧ (∀ i, a 0 i = 0) ∧
      (∃ (w : Mode d) (e : Fin d), w ≠ 0 ∧ a w e = ((A / 2 : ℝ) : ℂ)) ∧
      g.finiteCharge :=
  ShearGeneral.exists_nonzero_finiteCharge hd ν hν A hA

example {ν : ℝ} {a : Coeff 1} (g : PeriodicGalerkinTower ν a) : g.finiteCharge :=
  DimensionOne.finiteCharge g

example {d : ℕ} {ν : ℝ}
    (wp : ∀ a : Euclidean.Datum d, AllDimensions.WholeSpaceInputs ν a)
    (pp : ∀ a : AllDimensions.PeriodicDatum d, AllDimensions.PeriodicInputs ν a) :
    (AllDimensions.NSE_A d ν ↔ ∀ a, Euclidean.FiniteAction (wp a).family) ∧
    (AllDimensions.NSE_B d ν ↔ ∀ a, Periodic.FiniteAction (pp a).tower) :=
  AllDimensions.modified_nse_dimension_action wp pp

example {ν : ℝ} (hν : 0 < ν) (a : AllDimensions.PeriodicDatum 2)
    (g : PeriodicGalerkinTower ν (Physical.coeff a.val)) : Periodic.FiniteAction g :=
  AllDimensions.torus_two_finiteAction hν a g

example {d : ℕ} {ν : ℝ} {a : AllDimensions.PeriodicDatum d}
    (p : AllDimensions.PeriodicInputs ν a) :
    Periodic.Regular ν a.val ↔ ∀ h : ℕ,
      CoefficientCriterion.BoundedOn (unitModes d) p.tower.coeff ((h : ℝ) + 1) :=
  CoefficientCriterion.regular_iff_bounded_coefficients p

example :
    (⋃ v : {ν : ℝ // 0 < ν}, NativeCoverage.fourierClass v.val v.property) =
      NativeCoverage.smoothData :=
  NativeCoverage.iUnion_fourierClass_eq_smoothData

example (ν : ℝ) (hν : 0 < ν) (a : Field) (ha : SmoothSigmaZero a)
    (hs : QuasiFeffermanB.physicalHalfEnergy a < ENNReal.ofReal (2 * Real.pi * ν ^ 2)) :
    a ∈ NativeCoverage.fourierClass ν hν ∧ Native.Regular3 ν a :=
  ⟨NativeCoverage.mem_fourierClass_of_criticalHalfEnergy_lt ν hν a ha hs,
   NativeCoverage.regular3_of_criticalHalfEnergy_lt ν hν a ha hs⟩

example {ν : ℝ} (hν : 0 < ν)
    (p : ∀ a : AllDimensions.PeriodicDatum 2, AllDimensions.PeriodicInputs ν a) :
    {a : AllDimensions.PeriodicDatum 2 | ∀ H : ℝ, 0 ≤ H →
      CoefficientCriterion.BoundedOn (unitModes 2) (p a).tower.coeff H} = Set.univ :=
  TwoDimensional.boundedOn_class_eq_univ hν p

example (ν : ℝ) (hν : 0 < ν) (a : Field) (ha : SmoothSigmaZero a)
    (hs : (∑' ki, NativeCoverage.latticeHalfTerm a ki) < ν ^ 2) :
    a ∈ NativeCoverage.fourierClass ν hν ∧ Native.Regular3 ν a :=
  NativeCoverage.covered_of_lattice_sum_lt ν hν a ha hs

example (ν : ℝ) (hν : 0 < ν) (a : Field) (hf : a ∈ NativeCoverage.fourierClass ν hν) :
    Native.Regular3 ν a :=
  NativeCoverage.regular3_of_mem_fourierClass ν hν a hf

example (ν : ℝ) (hν : 0 < ν) (L : ℝ) (hL : 0 ≤ L)
    (h : NativeCoverage.RemainingHighTest ν hν L) : EhrenfestObstruction.NSE_B ν :=
  NativeCoverage.nseB_of_remaining_interactions ν hν L hL h

example (ν : ℝ) (hν : 0 < ν) (S : ℝ) (hS : 0 ≤ S) :
    ∃ a : Field, SmoothSigmaZero a ∧ QuasiFeffermanB.physicalHalfEnergy a = ENNReal.ofReal S ∧
      a ∈ NativeCoverage.fourierClass ν hν ∧ Native.Regular3 ν a :=
  ShearExamples.exists_covered_with_halfEnergy ν hν S hS
