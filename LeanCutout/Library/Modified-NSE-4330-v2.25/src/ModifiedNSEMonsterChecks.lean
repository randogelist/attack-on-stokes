import ModifiedNSE.MonsterTheorem
import ModifiedNSE.MonsterEuclidean

/-! Public viscosity-union statements with their respective hypotheses. -/

set_option autoImplicit false

namespace ModifiedNSE
noncomputable section
open scoped NNReal ENNReal

example (d : ℕ) (Q : ℝ → Physical.Field d → ℝ≥0) :
    (⋃ v : {ν : ℝ // 0 < ν}, Monster.fourierClass Q v.val) =
      {a : Physical.Field d | Periodic.Admissible a} :=
  monster_theorem_fourier d Q

example (d : ℕ) (Q : ℝ → Physical.Field d → ℝ≥0)
    (fronts : ∀ a : AllDimensions.PeriodicDatum d,
      Nonempty (AllDimensions.PeriodicInputs (Monster.viscosity a.val) a)) :
    (⋃ v : {ν : ℝ // 0 < ν}, Monster.jointClass Q v.val) =
      {a : Physical.Field d | Periodic.Admissible a} :=
  monster_theorem d Q fronts

example (d : ℕ) (fronts : ∀ a : AllDimensions.PeriodicDatum d,
    Nonempty (AllDimensions.PeriodicInputs (Monster.viscosity a.val) a)) :
    (⋃ v : {ν : ℝ // 0 < ν}, {a : Physical.Field d | Periodic.Regular v.val a}) =
      {a : Physical.Field d | Periodic.Admissible a} :=
  monster_theorem_regular d fronts

example {d : ℕ} {ν : ℝ} {a : AllDimensions.PeriodicDatum d}
    (p : AllDimensions.PeriodicInputs ν a) {cost : ℝ → ℝ} {eligible : ℝ → Prop}
    {B r : ℝ} (b : SingleWindow.RestartBudget p.lifetime cost eligible B r) :
    (Periodic.Regular ν a.val ↔ ENNReal.ofReal (B / r) < p.lifetime) ∧
    (ENNReal.ofReal (B / r) < p.lifetime ↔
      WindowComparison.peakLimit (Periodic.cutoffCharge p.tower) (B / r) < ⊤) :=
  monster_theorem_iff p b

example :
    (⋃ v : {ν : ℝ // 0 < ν}, nativeMonsterClass v.val v.property) =
      {a : SingularClosure.Field | SingularClosure.SmoothSigmaZero a} :=
  monster_theorem_three

example :
    (⋃ v : {ν : ℝ // 0 < ν}, {a : SingularClosure.Field | Native.Regular3 v.val a}) =
      {a : SingularClosure.Field | SingularClosure.SmoothSigmaZero a} :=
  monster_theorem_three_regular

example {d : ℕ} (Q : Euclidean.Datum d → ℝ → ℝ)
    (hQ : ∀ (a : Euclidean.Datum d) (ν : ℝ), 0 < ν → 0 ≤ Q a ν)
    {ε : ℝ} (hε : 0 < ε)
    (inputs : ∀ a : Euclidean.Datum d,
      AllDimensions.WholeSpaceInputs (Euclidean.admissionViscosity ε a) a)
    (control : ∀ a : Euclidean.Datum d,
      ∃ K : ℝ≥0, Euclidean.SmallDataChargeControl (inputs a) ε K) :
    (⋃ v : {ν : ℝ // 0 < ν}, Euclidean.jointWindowClass Q v.val) =
      {f : SchwartzMap (Euclidean.Space d) (Euclidean.Space d) |
        ∀ x, Euclidean.divergence f x = 0} :=
  Euclidean.monster_theorem Q hQ hε inputs control

end
end ModifiedNSE
