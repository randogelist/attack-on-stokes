import FRONTIER10C.Spine.Test

/-! E10. The entire family of single Euler derivatives admits the same
two-case prime test. No path bit after the first enters the program. -/
set_option autoImplicit false
namespace FRONTIER10C

/-- The depth-one key is 2 or 3. Its factorial is 2 or 6. -/
def firstDegree (bit : Bool) : ℕ := if bit then 6 else 2

theorem first_marker (w : Path) : marker w 1 = firstDegree (w 0) := by
  change Nat.factorial (2 * 1 + (if w 0 then 1 else 0)) = firstDegree (w 0)
  cases w 0 <;> decide

theorem first_marker_cases (w : Path) : marker w 1 = 2 ∨ marker w 1 = 6 := by
  rw [first_marker]
  cases w 0 <;> decide

theorem coeff_before_first (w : Path) (j m : ℕ) (hm : m < marker w 1) :
    PowerSeries.coeff m (jet (w,j)) = 0 := by
  rw [jet, PowerSeries.coeff_mk, jetCoeff]
  apply Finset.sum_eq_zero
  intro d _
  have h : m < marker w (d+1) :=
    hm.trans_le ((marker_strict w).monotone (Nat.succ_pos d))
  exact if_neg h.ne'

theorem coeff_at_first (w : Path) (j : ℕ) :
    PowerSeries.coeff (marker w 1) (jet (w,j)) = (marker w 1 : ℚ)^j := by
  rw [jet, PowerSeries.coeff_mk, jetCoeff]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (marker_pos w 1))]
  · simp
  · intro d _ hd
    have hne : marker w (d+1) ≠ marker w 1 := by
      intro he
      have h := (marker_strict w).injective he
      omega
    exact if_neg hne

theorem first_coefficient (w : Path) :
    PowerSeries.coeff (marker w 1) (jet (w,0)) = 1 := by
  rw [coeff_at_first, pow_zero]

/-- Raising the marker to the Euler order does not introduce a larger prime factor. -/
theorem first_power_unit {m p : ℕ} (hm : 0 < m) (hp : Nat.Prime p)
    (hlt : m < p) (j : ℕ) : UnitAt ((m : ℚ)^j) p := by
  have hnd : ¬ p ∣ m := fun hd => (not_le_of_gt hlt) (Nat.le_of_dvd hm hd)
  have he : m ^ j % p ≠ 0 :=
    fun h => hnd (hp.dvd_of_dvd_pow (Nat.dvd_iff_mod_eq_zero.mpr h))
  have hd : 1 % p ≠ 0 := by
    rw [Nat.mod_eq_of_lt hp.one_lt]
    exact one_ne_zero
  unfold UnitAt
  rw [← Nat.cast_pow, Rat.num_natCast, Rat.den_natCast]
  rw [Int.natAbs_natCast]
  exact ⟨he, hd⟩

theorem gate_jet_iff (w : Path) (j p : ℕ) :
    Gate (jet (w,j)) p ↔ Nat.Prime p ∧ marker w 1 < p := by
  constructor
  · rintro ⟨hp,m,_,hmp,hu⟩
    refine ⟨hp, lt_of_le_of_lt ?_ hmp⟩
    by_contra! h
    exact unitAt_ne_zero hu (coeff_before_first w j m h)
  · rintro ⟨hp, hlt⟩
    refine ⟨hp, marker w 1, marker_pos w 1, hlt, ?_⟩
    rw [coeff_at_first]
    exact first_power_unit (marker_pos w 1) hp hlt j

def runFirst (bit : Bool) (p : ℕ) : Bool :=
  decide (Nat.Prime p ∧ firstDegree bit < p)

theorem runFirst_iff (w : Path) (j p : ℕ) :
    runFirst (w 0) p = true ↔ Gate (jet (w,j)) p := by
  rw [gate_jet_iff, first_marker, runFirst, decide_eq_true_eq]

theorem runFirst_eq_runTest {a : ℕ → ℚ} (w : Path) (j p : ℕ)
    (ha : ∀ m : ℕ, 0 < m → m < p → a m = PowerSeries.coeff m (jet (w,j))) :
    runFirst (w 0) p = true ↔ runTest a p = true :=
  (runFirst_iff w j p).trans (runTest_iff_on_prefix ha).symm

theorem gate_all_jets_iff (p : ℕ) :
    (∀ w : Path, ∀ j : ℕ, Gate (jet (w,j)) p) ↔ Nat.Prime p ∧ 7 ≤ p := by
  constructor
  · intro h
    have h' := (gate_jet_iff (fun _ => true) 0 p).mp (h (fun _ => true) 0)
    rw [first_marker] at h'
    change Nat.Prime p ∧ 6 < p at h'
    exact ⟨h'.1, Nat.succ_le_of_lt h'.2⟩
  · rintro ⟨hp, h7⟩ w j
    apply (gate_jet_iff w j p).mpr
    refine ⟨hp, ?_⟩
    rcases first_marker_cases w with hm | hm <;> omega

theorem gate_seven_jet (w : Path) (j : ℕ) : Gate (jet (w,j)) 7 :=
  (gate_all_jets_iff 7).mpr ⟨by decide, le_rfl⟩ w j

theorem gate_seven (w : Path) : Gate (jet (w,0)) 7 := gate_seven_jet w 0

end FRONTIER10C
