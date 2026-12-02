import ModifiedNSE.ViscosityUnionAB
import ModifiedNSE.BoxFourierMoment
import ModifiedNSE.PhysicalThresholdRay
import ModifiedNSE.SmallDataAB
import ModifiedNSE.NativeBoxViscosity
import ModifiedNSE.SobolevBallAdmission
import ModifiedNSE.FourierTimeLimit
import ModifiedNSE.PhysicalLimitVelocity

/-! Typed examples for datum-dependent viscosity and the two domain contracts. -/

set_option autoImplicit false

namespace ModifiedNSE
noncomputable section
open scoped ENNReal ContDiff

example (d : ℕ) :
    (⋃ v : {ν : ℝ // 0 < ν}, {a : Physical.Field d | Periodic.Regular v.val a}) =
      {a : Physical.Field d | Periodic.Admissible a} :=
  (monster_theorem_nseab d).1

example {d : ℕ} (a : Physical.Field d) (ha : Periodic.Admissible a)
    (ν : ℝ) (hν : Wiener.C d * ViscosityUnion.initialMoment a < ν) :
    Periodic.Regular ν a :=
  regular_above_fourier_threshold a ha ν hν

example (d : ℕ) (ν : ℝ) :
    (AllDimensions.NSE_A d ν ↔ AllDimensions.NSE_B d ν) ↔
      ((∃ a : Euclidean.Datum d, ¬ Euclidean.Regular ν a) ↔
       ∃ b : AllDimensions.PeriodicDatum d, ν ≤ ViscosityUnion.viscosityThreshold b.val ∧
         ¬ Periodic.Regular ν b.val) :=
  nseab_equivalence_iff_large_fourier_obstruction d ν

open MethbokeAddon MethbokeAddon.NSEABReduction in
example {ν : ℝ} (hν : 0 < ν) (boxes : ExpandingBoxCriterion ν)
    (transfer : TowerObstruction ν ↔ PeriodicObstruction ν) :
    (∀ a : R3Ehrenfest.SmoothDatum, ∀ m : ℕ, CofinalBound (BoundedBox ν a m)) ↔
      Native.PeriodicFourierCoverage ν :=
  NativeBoxes.whole_boxes_iff_periodic_fourier_coverage hν boxes transfer

example (d m : ℕ) {δ ε : ℝ} (hε : 0 < ε) (whole : SmallDataAB.A d δ)
    (transfer : SmallDataAB.obstructionB d m ε → SmallDataAB.obstructionA d δ) :
    (⋃ v : {ν : ℝ // 0 < ν}, {a : Physical.Field d | Periodic.Regular v.val a}) =
      {a : Physical.Field d | Periodic.Admissible a} :=
  monster_theorem_regular_via_nseab d m hε whole transfer

example (d m : ℕ) {δ ε : ℝ} (hε : 0 < ε) (whole : SmallDataAB.A d δ)
    (compare : SmallDataAB.PeakComparison d m δ ε) :
    (⋃ v : {ν : ℝ // 0 < ν}, {a : Physical.Field d | Periodic.Regular v.val a}) =
      {a : Physical.Field d | Periodic.Admissible a} :=
  monster_theorem_regular_via_nseab d m hε whole (SmallDataAB.transfer_of_peakComparison compare)

example (d m : ℕ) {ε : ℝ} (hε : 0 < ε)
    (small : ∀ a : Physical.Field d, Periodic.Admissible a →
      HomogeneousSobolevSmall m ε a → Periodic.Regular 1 a) :
    (⋃ v : {ν : ℝ // 0 < ν}, {a : Physical.Field d | Periodic.Regular v.val a}) =
      {a : Physical.Field d | Periodic.Admissible a} :=
  monster_theorem_regular_of_homogeneousSobolev d m hε small

example (d : ℕ) (a : Physical.Field d) {ν : ℝ} (hν : 0 < ν) :
    Periodic.Regular ν a ↔ Periodic.Regular 1 (Periodic.scaleField ν⁻¹ a) :=
  Periodic.regular_iff_unit_scale hν a

example (d : ℕ) :
    (⋃ v : {ν : ℝ // 0 < ν}, AllOrderMoments.fourierClass d v.val) =
      ViscosityUnion.smoothData d :=
  AllOrderMoments.iUnion_fourierClass_eq_smoothData d

example (d : ℕ) (hd : d ≤ 1) :
    (⋃ v : {ν : ℝ // 0 < ν}, {a : Physical.Field d | Periodic.Regular v.val a}) =
      ViscosityUnion.smoothData d :=
  monster_theorem_regular_of_le_one d hd

example {d : ℕ} (a : Physical.Field d) (ha : Periodic.Admissible a)
    (g : PeriodicGalerkinTower (Monster.viscosity a) (Physical.coeff a)) (k : Mode d) (i : Fin d)
    (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => GalerkinCoefficientLimit.coeff g s k i)
      (FourierEvolutionLimit.rhs (Monster.viscosity a) (GalerkinCoefficientLimit.coeff g t) k i)
      (Set.Ici 0) t :=
  GalerkinCoefficientLimit.evolution a ha g k i t ht

end
end ModifiedNSE
