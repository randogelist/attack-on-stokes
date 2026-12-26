import MasterPackage.HardyLittlewood.RoughFourth.Spine.Ordered

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace MasterPackage.HardyLittlewood.RoughFourth

/-! Revision 8, §§36 and 41. At η = 1/j the three cutoffs have exact
integer comparisons. The asymptotic statements concern large j and X. -/

def eta (j : ℕ) : ℝ := 1 / (j : ℝ)
def gap (j : ℕ) : ℝ := Real.sqrt (eta j)
def rho : ℝ := 1 / 10000
def sigmaLevel : ℝ := 1 / 2 + rho / 2
def plateauRatio : ℝ := 1 - rho / 2
def logScale (X m : ℕ) : ℝ := Real.log (m : ℝ) / Real.log (X : ℝ)

def bump (t : ℝ) : ℝ := if 0 < t then Real.exp (-1 / t) else 0

def profile (a b t : ℝ) : ℝ :=
  if t ≤ a then 1 else if b ≤ t then 0 else
    let u := (t - a) / (b - a)
    bump (1-u) / (bump u + bump (1-u))

/-- The empty divisor contributes one, even at small X. -/
def divisorProfile (X : ℕ) (a b : ℝ) (d : ℕ) : ℝ :=
  if d = 1 then 1 else profile a b (logScale X d)

def orderedSquare (X : ℕ) (s : Finset ℕ) (q : ℕ) (a b : ℝ) : ℝ :=
  mobiusSquare (s.filter (· < q)) (divisorProfile X a b)

theorem orderedSquare_nonneg (X : ℕ) (s : Finset ℕ) (q : ℕ) (a b : ℝ) :
    0 ≤ orderedSquare X s q a b :=
  mobiusSquare_nonneg _ _

theorem orderedSquare_first {s : Finset ℕ} {q : ℕ}
    (h : ∀ l ∈ s, q ≤ l) (X : ℕ) (a b : ℝ) :
    orderedSquare X s q a b = 1 := by
  unfold orderedSquare
  exact mobiusSquare_below_min h (by simp [divisorProfile])

theorem orderedSquare_zero {X q : ℕ} {s : Finset ℕ} {a b : ℝ}
    (hne : (s.filter (· < q)).Nonempty)
    (h : ∀ t ∈ (s.filter (· < q)).powerset, logScale X (∏ p ∈ t, p) ≤ a) :
    orderedSquare X s q a b = 0 := by
  unfold orderedSquare
  apply mobiusSquare_plateau hne
  intro t ht
  simp [divisorProfile, profile, h t ht]

def oneMark (X : ℕ) (s : Finset ℕ) (p : ℕ) : ℝ :=
  let b := (sigmaLevel - logScale X p) / 2
  orderedSquare X s p (plateauRatio * b) b

/-- none selects the constant weight 1 in the quarter-power corner. -/
def pairWindow (j : ℕ) (s : ℝ) : Option (ℝ × ℝ) :=
  if s ≤ 3 / 8 then
    let g := gap j
    if 1 / 2 - 2*g < s then none else
      let b := (1 / 2 - g - s) / 2
      some ((if s < 2*g then b/2 else max (b/2) (1/4 - s)), b)
  else
    let d := 1/2 - s
    if d < (2 : ℝ)^20 * eta j then none else
      let b := (d - Real.sqrt (eta j * d)) / 2
      some (b/2, b)

def twoMarks (j X : ℕ) (s : Finset ℕ) (q p : ℕ) : ℝ :=
  match pairWindow j (logScale X q + logScale X p) with
  | none => 1
  | some ab => orderedSquare X s q ab.1 ab.2

theorem twoMarks_nonneg (j X : ℕ) (s : Finset ℕ) (q p : ℕ) :
    0 ≤ twoMarks j X s q p := by
  unfold twoMarks
  split
  · exact zero_le_one
  · exact orderedSquare_nonneg _ _ _ _ _

theorem twoMarks_first {s : Finset ℕ} {q : ℕ} (h : ∀ l ∈ s, q ≤ l)
    (j X p : ℕ) : twoMarks j X s q p = 1 := by
  unfold twoMarks
  split
  · rfl
  · exact orderedSquare_first h _ _ _

/-- The input contains the selected primes above z. All primes below a
mark necessarily pass that mark's upper cutoff as well. -/
def belowQuarter (X : ℕ) (s : Finset ℕ) : Finset ℕ := s.filter (fun p => p^4 ≤ X)
def belowRoot (X : ℕ) (s : Finset ℕ) : Finset ℕ := s.filter (fun p => p^2 ≤ 3*X)

def U (j X : ℕ) (s : Finset ℕ) : ℝ :=
  upperOn (belowQuarter X s) (twoMarks j X (belowQuarter X s))

def V (X : ℕ) (s : Finset ℕ) : ℝ :=
  lowerOn (belowRoot X s) (oneMark X (belowRoot X s))

theorem U_nonneg (j X : ℕ) (s : Finset ℕ) : 0 ≤ U j X s := by
  unfold U
  apply upperOn_nonneg
  · intro q _ p _ _
    exact twoMarks_nonneg _ _ _ _ _
  · intro q _ h p _ _
    exact twoMarks_first h _ _ _

theorem V_nonpos {X : ℕ} {s : Finset ℕ} (hs : (belowRoot X s).Nonempty) :
    V X s ≤ 0 := by
  unfold V
  apply lowerOn_nonpos hs
  · intro p _
    exact orderedSquare_nonneg _ _ _ _ _
  · intro q _ h
    exact orderedSquare_first h _ _ _

/-- For j ≥ 1 this is exactly P⁻(m) > X^(1/j). -/
def Rough (j X m : ℕ) : Prop := ∀ p ∈ m.primeFactors, X < p^j

def primeInd (m : ℕ) : ℝ := if m.Prime then 1 else 0

def RU (j X m : ℕ) : ℝ := by
  classical
  exact if Rough j X m then U j X m.primeFactors else 0

def RV (j X m : ℕ) : ℝ := by
  classical
  exact if Rough j X m then V X m.primeFactors else 0

theorem prime_rough {j X m : ℕ} (hj : 1 ≤ j) (hm : X < m) (hp : m.Prime) :
    Rough j X m := by
  intro p hmem
  rw [hp.primeFactors, Finset.mem_singleton] at hmem
  subst p
  have h : m ^ 1 ≤ m ^ j := Nat.pow_le_pow_right hp.pos hj
  rw [pow_one] at h
  exact lt_of_lt_of_le hm h

theorem prime_UV {j X m : ℕ} (hj : 1 ≤ j) (hX : 4 ≤ X) (hm : X < m)
    (hp : m.Prime) : RU j X m = 1 ∧ RV j X m = 1 := by
  classical
  have hr := prime_rough hj hm hp
  have hs : 3*X < m^2 := by
    rw [pow_two]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 3))
      (Nat.mul_le_mul_right m (by omega))
  have hq : X < m^4 := by
    have h : m ^ 1 ≤ m ^ 4 := Nat.pow_le_pow_right hp.pos (by decide)
    rw [pow_one] at h
    exact lt_of_lt_of_le hm h
  have hy : belowQuarter X m.primeFactors = ∅ := by
    simpa [belowQuarter, hp.primeFactors] using hq
  have hroot : belowRoot X m.primeFactors = ∅ := by
    simpa [belowRoot, hp.primeFactors] using hs
  simp only [RU, RV, if_pos hr, U, V, hy, hroot, upperOn_empty, lowerOn_empty] <;> simp

theorem composite_root_mark {X m : ℕ} (hm : 1 < m) (hmX : m ≤ 3*X)
    (hc : ¬m.Prime) : (belowRoot X m.primeFactors).Nonempty := by
  refine ⟨m.minFac, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
  · exact (Nat.minFac_prime hm.ne').mem_primeFactors (Nat.minFac_dvd m) (by omega)
  · exact (Nat.minFac_sq_le_self (by omega : 0 < m) hc).trans hmX

/- On the summation interval P = RP, so W and E have the following
factorizations which also give the prime-anchored rows of (122). -/
def W (j X m : ℕ) : ℝ := RU j X m - primeInd m
def E (j X m : ℕ) : ℝ := primeInd m - RV j X m
def K (j X m : ℕ) : ℝ := RU j X m - RV j X m

theorem K_eq (j X m : ℕ) : K j X m = W j X m + E j X m := by
  unfold K W E
  ring

theorem prime_weights {j X m : ℕ} (hj : 1 ≤ j) (hX : 4 ≤ X) (hm : X < m)
    (hp : m.Prime) : W j X m = 0 ∧ E j X m = 0 ∧ K j X m = 0 := by
  obtain ⟨hu, hv⟩ := prime_UV hj hX hm hp
  simp [W, E, K, primeInd, hp, hu, hv]

theorem weights_nonneg {j X m : ℕ} (hj : 1 ≤ j) (hX : 4 ≤ X) (hm : X < m)
    (hmX : m ≤ 3*X) :
    0 ≤ W j X m ∧ 0 ≤ E j X m ∧ 0 ≤ K j X m := by
  classical
  rw [K_eq]
  suffices hh : 0 ≤ W j X m ∧ 0 ≤ E j X m from
    ⟨hh.1, hh.2, add_nonneg hh.1 hh.2⟩
  by_cases hp : m.Prime
  · obtain ⟨ha, hb, _⟩ := prime_weights hj hX hm hp
    simp [ha, hb]
  have hu := U_nonneg j X m.primeFactors
  have hv := V_nonpos (composite_root_mark (by omega) hmX hp)
  by_cases hr : Rough j X m
  · simpa [W, E, RU, RV, primeInd, hp, hr] using And.intro hu hv
  · simp [W, E, RU, RV, primeInd, hp, hr]

end MasterPackage.HardyLittlewood.RoughFourth
