import FrontierArchive.Crown.Arithmetic
import FrontierArchive.Crown.ProductCorrection

open scoped BigOperators

namespace CollatzHalfHeight

/-- An actual first arrival, measured in shortcut steps. -/
def FirstHit (n m d : ℕ) : Prop :=
  iter d n = m ∧ ∀ k < d, iter k n ≠ m

/-- Odd preterminal times of an actual shortcut trajectory. -/
def oddTimes (n d : ℕ) : Finset ℕ :=
  (Finset.range d).filter (fun k => iter k n % 2 ≠ 0)

def oddCount (n d : ℕ) : ℕ := (oddTimes n d).card

def oddStates (n d : ℕ) : Finset ℕ :=
  (oddTimes n d).image (fun k => iter k n)

noncomputable def correction (n d : ℕ) : ℝ :=
  ∏ k ∈ oddTimes n d, (1 + 1 / (3 * (iter k n : ℝ)))

theorem oddTimes_not_mem (n d : ℕ) : d ∉ oddTimes n d := by
  simp [oddTimes]

theorem oddTimes_succ_even {n d : ℕ} (h : iter d n % 2 = 0) :
    oddTimes n (d + 1) = oddTimes n d := by
  ext i
  simp only [oddTimes, Finset.mem_filter, Finset.mem_range]
  by_cases hi : i = d
  · subst i
    simp [h]
  · rw [show i < d + 1 ↔ i < d by omega]

theorem oddTimes_succ_odd {n d : ℕ} (h : iter d n % 2 ≠ 0) :
    oddTimes n (d + 1) = insert d (oddTimes n d) := by
  ext i
  simp only [oddTimes, Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
  by_cases hi : i = d
  · subst i
    exact ⟨fun _ => Or.inl rfl, fun _ => ⟨Nat.lt_succ_self d, h⟩⟩
  · simp only [hi, false_or, show i < d + 1 ↔ i < d by omega]

theorem oddCount_succ_even {n d : ℕ} (h : iter d n % 2 = 0) :
    oddCount n (d + 1) = oddCount n d := by
  simp only [oddCount, oddTimes_succ_even h]

theorem oddCount_succ_odd {n d : ℕ} (h : iter d n % 2 ≠ 0) :
    oddCount n (d + 1) = oddCount n d + 1 := by
  simp [oddCount, oddTimes_succ_odd h, oddTimes_not_mem]

theorem correction_succ_even {n d : ℕ} (h : iter d n % 2 = 0) :
    correction n (d + 1) = correction n d := by
  simp only [correction, oddTimes_succ_even h]

theorem correction_succ_odd {n d : ℕ} (h : iter d n % 2 ≠ 0) :
    correction n (d + 1) =
      (1 + 1 / (3 * (iter d n : ℝ))) * correction n d := by
  simp [correction, oddTimes_succ_odd h, oddTimes_not_mem]

theorem shortcut_clock_even {x : ℕ} (h : x % 2 = 0) :
    (2 : ℝ) * (shortcut x : ℝ) = (x : ℝ) := by
  have hx : 2 * shortcut x = x := by
    unfold shortcut
    rw [if_pos h]
    omega
  exact_mod_cast hx

theorem shortcut_clock_odd {x : ℕ} (h : x % 2 ≠ 0) :
    (2 : ℝ) * (shortcut x : ℝ) = 3 * (x : ℝ) + 1 := by
  have hx : 2 * shortcut x = 3 * x + 1 := by
    unfold shortcut
    rw [if_neg h]
    omega
  exact_mod_cast hx

/-- Exact telescoping of every shortcut step, including initial doublings. -/
theorem CLOCK_PRODUCT_IDENTITY {n : ℕ} (hn : 0 < n) (d : ℕ) :
    (2 : ℝ) ^ d * (iter d n : ℝ) =
      (3 : ℝ) ^ (oddCount n d) * (n : ℝ) * correction n d := by
  induction d with
  | zero => simp [oddCount, oddTimes, correction]
  | succ d ih =>
      by_cases h : iter d n % 2 = 0
      · rw [iter_succ, oddCount_succ_even h, correction_succ_even h]
        calc
          (2 : ℝ) ^ (d + 1) * (shortcut (iter d n) : ℝ) =
              (2 : ℝ) ^ d * (2 * (shortcut (iter d n) : ℝ)) := by
                rw [pow_succ]
                ring
          _ = (2 : ℝ) ^ d * (iter d n : ℝ) := by
                rw [shortcut_clock_even h]
          _ = _ := ih
      · have hx : 0 < (iter d n : ℝ) := by
          exact_mod_cast iter_pos hn d
        have hstep :
            (2 : ℝ) * (shortcut (iter d n) : ℝ) =
              3 * (iter d n : ℝ) * (1 + 1 / (3 * (iter d n : ℝ))) := by
          rw [shortcut_clock_odd h]
          field_simp [ne_of_gt hx]
          <;> ring
        rw [iter_succ, oddCount_succ_odd h, correction_succ_odd h]
        calc
          (2 : ℝ) ^ (d + 1) * (shortcut (iter d n) : ℝ) =
              (2 : ℝ) ^ d * (2 * (shortcut (iter d n) : ℝ)) := by
                rw [pow_succ]
                ring
          _ = (3 * (1 + 1 / (3 * (iter d n : ℝ)))) *
              ((2 : ℝ) ^ d * (iter d n : ℝ)) := by
                rw [hstep]
                ring
          _ = (3 * (1 + 1 / (3 * (iter d n : ℝ)))) *
              ((3 : ℝ) ^ (oddCount n d) * (n : ℝ) * correction n d) := by
                rw [ih]
          _ = _ := by
                rw [pow_succ]
                ring

theorem firstHit_no_repeat {n m d i j : ℕ}
    (hFirst : FirstHit n m d) (hij : i < j) (hjd : j ≤ d)
    (hEqual : iter i n = iter j n) : False := by
  have hjplus : j + (d - j) = d := by omega
  have hless : i + (d - j) < d := by omega
  have hEarly : iter (i + (d - j)) n = m := by
    calc
      iter (i + (d - j)) n = iter (d - j) (iter i n) := iter_add i (d-j) n
      _ = iter (d - j) (iter j n) := by rw [hEqual]
      _ = iter (j + (d - j)) n := (iter_add j (d-j) n).symm
      _ = iter d n := by rw [hjplus]
      _ = m := hFirst.1
  exact hFirst.2 _ hless hEarly

/-- First-arrival injectivity needs no exclusion of periodic orbits. -/
theorem firstHit_prefix_injective {n m d : ℕ} (hFirst : FirstHit n m d) :
    Set.InjOn (fun k => iter k n) (Set.Iio d) := by
  intro i hi j hj hEqual
  change i < d at hi
  change j < d at hj
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim (firstHit_no_repeat hFirst hij (by omega) hEqual)
  · exact hij
  · exact False.elim (firstHit_no_repeat hFirst hij (by omega) hEqual.symm)

theorem oddTimes_state_injective {n m d : ℕ} (hFirst : FirstHit n m d) :
    Set.InjOn (fun k => iter k n) (↑(oddTimes n d) : Set ℕ) := by
  intro i hi j hj hEqual
  have hi' : i < d := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  have hj' : j < d := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
  exact firstHit_prefix_injective hFirst hi' hj' hEqual

theorem oddStates_card {n m d : ℕ} (hFirst : FirstHit n m d) :
    (oddStates n d).card = oddCount n d := by
  unfold oddStates oddCount
  exact Finset.card_image_iff.mpr (oddTimes_state_injective hFirst)

theorem correction_eq_oddStates {n m d : ℕ} (hFirst : FirstHit n m d) :
    correction n d =
      ∏ y ∈ oddStates n d, (1 + 1 / (3 * (y : ℝ))) := by
  unfold correction oddStates
  rw [Finset.prod_image (fun i hi j hj hEqual =>
    oddTimes_state_injective hFirst hi hj hEqual)]

theorem oddStates_positive {n : ℕ} (hn : 0 < n) (d : ℕ) :
    ∀ y ∈ oddStates n d, 0 < y := by
  intro y hy
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
  exact iter_pos hn k

/-- The additive correction along a first-arrival route is polynomial in its
number of odd steps. -/
theorem FIRST_HIT_CORRECTION_BOUND {n m d : ℕ}
    (hn : 0 < n) (hFirst : FirstHit n m d) :
    correction n d ≤ Real.sqrt ((oddCount n d : ℝ) + 1) := by
  rw [correction_eq_oddStates hFirst]
  have h := FINITE_CORRECTION_BOUND (oddStates n d) (oddStates_positive hn d)
  simpa only [oddStates_card hFirst] using h

/-- A quotient-free form of the inverse half-height weight estimate. -/
theorem FIRST_HIT_INVERSE_WEIGHT_BOUND {n m d : ℕ}
    (hn : 0 < n) (_hm : 0 < m) (hFirst : FirstHit n m d) :
    (2 : ℝ) ^ d * (m : ℝ) ≤
      (3 : ℝ) ^ (oddCount n d) *
        Real.sqrt ((oddCount n d : ℝ) + 1) * (n : ℝ) := by
  have hClock := CLOCK_PRODUCT_IDENTITY hn d
  rw [hFirst.1] at hClock
  calc
    (2 : ℝ) ^ d * (m : ℝ) =
        (3 : ℝ) ^ (oddCount n d) * (n : ℝ) * correction n d := hClock
    _ ≤ (3 : ℝ) ^ (oddCount n d) * (n : ℝ) *
        Real.sqrt ((oddCount n d : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (FIRST_HIT_CORRECTION_BOUND hn hFirst) (by positivity)
    _ = _ := by ring

end CollatzHalfHeight
