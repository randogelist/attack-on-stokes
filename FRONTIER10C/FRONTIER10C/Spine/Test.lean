import FRONTIER10C.Spine.Finite

/-! A bounded Boolean test with an explicit rational coefficient function. -/
set_option autoImplicit false
namespace FRONTIER10C

def runTest (a : ℕ → ℚ) (p : ℕ) : Bool :=
  decide (Nat.Prime p ∧ ∃ m ∈ Finset.range p, 0 < m ∧
    (a m).num.natAbs % p ≠ 0 ∧ (a m).den % p ≠ 0)

theorem runTest_iff_on_prefix {a : ℕ → ℚ} {H : Series} {p : ℕ}
    (ha : ∀ m : ℕ, 0 < m → m < p → a m = PowerSeries.coeff m H) :
    runTest a p = true ↔ Gate H p := by
  simp only [runTest, decide_eq_true_eq, Finset.mem_range, Gate, UnitAt]
  constructor
  · rintro ⟨hp, m, hmp, hm, hu⟩
    rw [ha m hm hmp] at hu
    exact ⟨hp, m, hm, hmp, hu⟩
  · rintro ⟨hp, m, hm, hmp, hu⟩
    rw [← ha m hm hmp] at hu
    exact ⟨hp, m, hmp, hm, hu⟩

theorem runTest_iff {a : ℕ → ℚ} {H : Series}
    (ha : ∀ m : ℕ, a m = PowerSeries.coeff m H) (p : ℕ) :
    runTest a p = true ↔ Gate H p :=
  runTest_iff_on_prefix (fun m _ _ => ha m)

end FRONTIER10C
