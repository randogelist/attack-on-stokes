import ModifiedNSE.PhysicalViscosityUnion
import ModifiedNSE.MonsterEuclidean

/-! Datum-dependent viscosity via the small-data version of the NSE-A/NSE-B
obstruction comparison. Both domain tests use unit viscosity. -/

set_option autoImplicit false

namespace ModifiedNSE
noncomputable section
open scoped ENNReal NNReal

namespace SmallDataAB

/-- Whole-space smooth Schwartz data in the initial Fourier ball of degree d−2 (natural subtraction). -/
def euclideanBall {d : ℕ} (δ : ℝ) (a : Euclidean.Datum d) : Prop :=
  Euclidean.fieldMoment (d - 2) a.value < ENNReal.ofReal (δ ^ 2)

def A (d : ℕ) (δ : ℝ) : Prop :=
  ∀ a : Euclidean.Datum d, euclideanBall δ a → Euclidean.Regular 1 a

def obstructionA (d : ℕ) (δ : ℝ) : Prop :=
  ∃ a : Euclidean.Datum d, euclideanBall δ a ∧ ¬ Euclidean.Regular 1 a

def obstructionB (d m : ℕ) (ε : ℝ) : Prop :=
  ∃ a : Physical.Field d, Periodic.Admissible a ∧
    AllOrderMoments.initialMoment m a < ε ∧ ¬ Periodic.Regular 1 a

theorem not_A_iff (d : ℕ) (δ : ℝ) : (¬ A d δ) ↔ obstructionA d δ := by
  classical
  constructor
  · intro h
    by_contra hn
    apply h
    intro a ha
    by_contra hb
    exact hn ⟨a, ha, hb⟩
  · rintro ⟨a, ha, hb⟩ h
    exact hb (h a ha)

theorem not_B_iff (d m : ℕ) (ε : ℝ) : (¬ UnitSmallData d m ε) ↔ obstructionB d m ε := by
  classical
  constructor
  · intro h
    by_contra hn
    apply h
    intro a ha hm
    by_contra hb
    exact hn ⟨a, ha, hm, hb⟩
  · rintro ⟨a, ha, hm, hb⟩ h
    exact hb (h a ha hm)

/-- The restricted version of the fixed-viscosity obstruction reduction.
For the A-to-B implication only the B-to-A direction on counterexamples is needed. -/
theorem A_to_B_iff (d m : ℕ) (δ ε : ℝ) :
    (A d δ → UnitSmallData d m ε) ↔ (obstructionB d m ε → obstructionA d δ) := by
  classical
  constructor
  · intro h hb
    exact (not_A_iff d δ).mp (fun ha => (not_B_iff d m ε).mpr hb (h ha))
  · intro h ha
    by_contra hb
    exact (not_A_iff d δ).mpr (h ((not_B_iff d m ε).mp hb)) ha

theorem equivalence_iff_obstruction_transfer (d m : ℕ) (δ ε : ℝ) :
    (A d δ ↔ UnitSmallData d m ε) ↔ (obstructionA d δ ↔ obstructionB d m ε) := by
  classical
  constructor
  · intro h
    exact ⟨fun badA => (not_B_iff d m ε).mp (fun hb => (not_A_iff d δ).mpr badA (h.mpr hb)),
      (A_to_B_iff d m δ ε).mp h.mp⟩
  · intro h
    refine ⟨(A_to_B_iff d m δ ε).mpr h.mpr, ?_⟩
    intro hb
    by_contra ha
    exact (not_B_iff d m ε).mpr (h.mp ((not_A_iff d δ).mp ha)) hb

/-- A matched whole-space small datum bounds the periodic Galerkin peaks at
the same unit viscosity. The finite constants may depend on the horizon. -/
def PeakComparison (d m : ℕ) (δ ε : ℝ) : Prop :=
  ∀ (b : AllDimensions.PeriodicDatum d), AllOrderMoments.initialMoment m b.val < ε →
    ∃ (a : Euclidean.Datum d) (_ : euclideanBall δ a)
      (w : AllDimensions.WholeSpaceInputs 1 a) (p : AllDimensions.PeriodicInputs 1 b),
      ∀ n : ℕ, ∃ C K : ℝ≥0,
        WindowComparison.normalizedPeak (Periodic.cutoffCharge p.tower) 1 ((n : ℝ) + 1) ≤
          (C : ℝ≥0∞) * WindowComparison.normalizedPeak
            (Euclidean.cutoffCharge w.family) 1 ((n : ℝ) + 1) + (K : ℝ≥0∞)

/-- A one-way quantitative comparison on the small balls supplies the
required direction of the obstruction transfer. -/
theorem transfer_of_peakComparison {d m : ℕ} {δ ε : ℝ} (compare : PeakComparison d m δ ε) :
    obstructionB d m ε → obstructionA d δ := by
  apply (A_to_B_iff d m δ ε).mp
  intro whole b hb hm
  let datum : AllDimensions.PeriodicDatum d := ⟨b, hb⟩
  obtain ⟨a, ha, w, p, hc⟩ := compare datum hm
  have hw := (AllDimensions.wholeSpace_datum zero_lt_one w).mp (whole a ha)
  apply (AllDimensions.periodic_datum zero_lt_one p).mpr
  intro n
  obtain ⟨C, K, hK⟩ := hc n
  exact hK.trans_lt (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top (hw n), ENNReal.coe_lt_top⟩)

/-- In the whole-space contract, the small-data charge estimate and the
finite-lifetime blow-up alternative give regularity on the unit ball. -/
theorem A_of_charge_control (d : ℕ) (δ : ℝ)
    (data : ∀ (a : Euclidean.Datum d), euclideanBall δ a →
      ∃ w : AllDimensions.WholeSpaceInputs 1 a,
        ∃ K : ℝ≥0, Euclidean.SmallDataChargeControl w δ K) : A d δ := by
  intro a ha
  obtain ⟨w, K, hc⟩ := data a ha
  have small : Euclidean.fieldMoment (d - 2) a.value < ENNReal.ofReal ((δ * 1) ^ 2) := by
    simpa only [euclideanBall, mul_one] using ha
  have hf := w.front.toEvolution
  have hi : Euclidean.fieldCharge a.value < ⊤ := hf.initialMoment_lt_top (d - 1)
  have hK : (K : ℝ≥0∞) * Euclidean.fieldCharge a.value < ⊤ :=
    ENNReal.mul_lt_top ENNReal.coe_lt_top hi
  apply (Euclidean.regular_iff_top w.front).mpr
  by_contra hne
  obtain ⟨t, ht, hbefore, hlarge⟩ :=
    (w.estimates.comparison hf).barrier (lt_top_iff_ne_top.mpr hne) _ hK
  exact (not_lt_of_ge (hc small t ⟨ht, hbefore⟩)) hlarge

end SmallDataAB

/-- At every positive viscosity above this datum's threshold the physical
periodic solution exists, using small-data A and B-obstruction transfer. -/
theorem regular_via_nseab {d m : ℕ} {δ ε : ℝ} (hε : 0 < ε)
    (whole : SmallDataAB.A d δ)
    (transfer : SmallDataAB.obstructionB d m ε → SmallDataAB.obstructionA d δ)
    (a : Physical.Field d) (ha : Periodic.Admissible a) (ν : ℝ) (hν : 0 < ν)
    (hlarge : AllOrderMoments.initialMoment m a / ε < ν) : Periodic.Regular ν a :=
  regular_of_unit_small_data hε ((SmallDataAB.A_to_B_iff d m δ ε).mpr transfer whole)
    a ha ν hν hlarge

/-- Small-data A and one direction of the obstruction link suffice for the
physical regularity union in arbitrary finite dimension. -/
theorem monster_theorem_regular_via_nseab (d m : ℕ) {δ ε : ℝ} (hε : 0 < ε)
    (whole : SmallDataAB.A d δ)
    (transfer : SmallDataAB.obstructionB d m ε → SmallDataAB.obstructionA d δ) :
    (⋃ v : {ν : ℝ // 0 < ν}, {a : Physical.Field d | Periodic.Regular v.val a}) =
      ViscosityUnion.smoothData d :=
  monster_theorem_regular_of_unit_small_data d m hε
    ((SmallDataAB.A_to_B_iff d m δ ε).mpr transfer whole)

end
end ModifiedNSE
