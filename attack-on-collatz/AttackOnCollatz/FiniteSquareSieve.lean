import AttackOnCollatz.FixedVarianceProvider

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AttackOnCollatz

/-- Literal odd squarefree sieve divisors. No prime asymptotic enters. -/
def oddSquarefreeDivisors (z : ℕ) : Finset ℕ :=
  (starts z).filter (fun d => d % 2 = 1 ∧ Squarefree d)

def oddSquarefreeHarmonic (z : ℕ) : ℝ :=
  ∑ d ∈ oddSquarefreeDivisors z, (d : ℝ)⁻¹

def sieveNumerator (z d : ℕ) : ℝ :=
  ∑ m ∈ oddSquarefreeDivisors z,
    if d ∣ m then
      (ArithmeticFunction.moebius (m/d) : ℝ) *
      (ArithmeticFunction.moebius m : ℝ) * (m : ℝ)⁻¹
    else 0

/-- Explicit, deliberately nonoptimal Selberg weights. -/
def oddSquarefreeWeight (z d : ℕ) : ℝ :=
  (d : ℝ) * sieveNumerator z d / oddSquarefreeHarmonic z

theorem mem_oddSquarefreeDivisors_bounds {z d : ℕ}
    (hd : d ∈ oddSquarefreeDivisors z) : 1 ≤ d ∧ d ≤ z :=
  Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1

theorem one_mem_oddSquarefreeDivisors (z : ℕ) (hz : 1 ≤ z) :
    1 ∈ oddSquarefreeDivisors z := by
  simp [oddSquarefreeDivisors, starts, hz]

theorem oddSquarefreeHarmonic_pos (z : ℕ) (hz : 1 ≤ z) :
    0 < oddSquarefreeHarmonic z := by
  have h := Finset.single_le_sum
    (f := fun d : ℕ => (d : ℝ)⁻¹)
    (fun d (_ : d ∈ oddSquarefreeDivisors z) => by positivity)
    (one_mem_oddSquarefreeDivisors z hz)
  change (1 : ℝ)⁻¹ ≤ oddSquarefreeHarmonic z at h
  norm_num at h
  linarith

theorem sieveNumerator_one (z : ℕ) :
    sieveNumerator z 1 = oddSquarefreeHarmonic z := by
  unfold sieveNumerator oddSquarefreeHarmonic
  apply Finset.sum_congr rfl
  intro m hm
  have hs : Squarefree m := (Finset.mem_filter.mp hm).2.2
  have hsq : (ArithmeticFunction.moebius m : ℝ)^2 = 1 := by
    exact_mod_cast (ArithmeticFunction.moebius_sq_eq_one_of_squarefree hs)
  simp only [one_dvd, if_true, Nat.div_one, ← pow_two, hsq, one_mul]

theorem oddSquarefreeWeight_one (z : ℕ) (hz : 1 ≤ z) :
    oddSquarefreeWeight z 1 = 1 := by
  unfold oddSquarefreeWeight
  rw [sieveNumerator_one, Nat.cast_one, one_mul,
    div_self (oddSquarefreeHarmonic_pos z hz).ne']

theorem sieveNumerator_abs_le (z d : ℕ) :
    |sieveNumerator z d| ≤ oddSquarefreeHarmonic z := by
  classical
  let f : ℕ → ℝ := fun m =>
    if d ∣ m then (ArithmeticFunction.moebius (m/d) : ℝ) *
      (ArithmeticFunction.moebius m : ℝ) * (m : ℝ)⁻¹ else 0
  change |∑ m ∈ oddSquarefreeDivisors z, f m| ≤ _
  calc
    _ ≤ ∑ m ∈ oddSquarefreeDivisors z, |f m| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le (oddSquarefreeDivisors z) f
    _ ≤ oddSquarefreeHarmonic z := by
      unfold oddSquarefreeHarmonic
      apply Finset.sum_le_sum
      intro m hm
      by_cases h : d ∣ m
      · have h₁ : |(ArithmeticFunction.moebius (m/d) : ℝ)| ≤ 1 := by
          exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := m/d))
        have h₂ : |(ArithmeticFunction.moebius m : ℝ)| ≤ 1 := by
          exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := m))
        simp only [f, if_pos h, abs_mul, abs_of_nonneg (show 0 ≤ (m : ℝ)⁻¹ by positivity)]
        calc
          _ ≤ (1*1 : ℝ)*(m : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul h₁ h₂ (abs_nonneg _) (by norm_num)) (by positivity)
          _ = _ := by ring
      · simp [f, h]

theorem oddSquarefreeWeight_abs_le (z d : ℕ) (hz : 1 ≤ z) :
    |oddSquarefreeWeight z d| ≤ (d : ℝ) := by
  have hg := oddSquarefreeHarmonic_pos z hz
  unfold oddSquarefreeWeight
  rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg d), abs_of_pos hg]
  exact (div_le_iff₀ hg).mpr
    (mul_le_mul_of_nonneg_left (sieveNumerator_abs_le z d) (by positivity))

theorem oddSquarefreeWeight_l1_le (z : ℕ) (hz : 1 ≤ z) :
    (∑ d ∈ oddSquarefreeDivisors z, |oddSquarefreeWeight z d|) ≤ (z : ℝ)^2 := by
  have hcard : (oddSquarefreeDivisors z).card ≤ z := by
    have hc : (oddSquarefreeDivisors z).card ≤ (starts z).card :=
      Finset.card_filter_le _ _
    simpa only [starts_card] using hc
  calc
    _ ≤ ∑ _d ∈ oddSquarefreeDivisors z, (z : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      exact (oddSquarefreeWeight_abs_le z d hz).trans
        (by exact_mod_cast (mem_oddSquarefreeDivisors_bounds hd).2)
    _ = ((oddSquarefreeDivisors z).card : ℝ)*(z : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (z : ℝ)*(z : ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = _ := by ring

/-- Exact row count and quadratic sieve energy. -/
def sieveRowCount (A : Finset ℕ) (d e : ℕ) : ℝ :=
  ((A.filter (fun n => d ∣ n ∧ e ∣ n)).card : ℝ)

def finiteSieveEnergy (D : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ d ∈ D, ∑ e ∈ D, w d*w e/(Nat.lcm d e : ℝ)

def finiteSieveSquareSum (A D : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ n ∈ A, (∑ d ∈ D, if d ∣ n then w d else 0)^2

/-- Exact finite expansion. The signed pair coefficients are retained. -/
theorem finiteSieveSquareSum_eq_rows (A D : Finset ℕ) (w : ℕ → ℝ) :
    finiteSieveSquareSum A D w =
      ∑ d ∈ D, ∑ e ∈ D, w d*w e*sieveRowCount A d e := by
  classical
  let a : ℕ → ℕ → ℝ := fun n d => if d ∣ n then w d else 0
  change (∑ n ∈ A, (∑ d ∈ D, a n d)^2) = _
  calc
    _ = ∑ n ∈ A, ∑ d ∈ D, ∑ e ∈ D, a n d*a n e := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [pow_two, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.mul_sum]
    _ = ∑ d ∈ D, ∑ e ∈ D, ∑ n ∈ A, a n d*a n e := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro e he
      calc
        _ = ∑ n ∈ A, if d ∣ n ∧ e ∣ n then w d*w e else 0 := by
          apply Finset.sum_congr rfl
          intro n hn
          by_cases h₁ : d ∣ n <;> by_cases h₂ : e ∣ n <;> simp [a,h₁,h₂]
        _ = _ := by
          unfold sieveRowCount
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          ring

/-- For row errors bounded in absolute value by 1, the square sieve
is bounded by the diagonalizable main term plus the squared L1 norm. -/
theorem finiteSieveSquareSum_le_energy (A D : Finset ℕ) (w : ℕ → ℝ)
    (Y : ℝ) (hrow : ∀ d ∈ D, ∀ e ∈ D,
      |sieveRowCount A d e-Y/(Nat.lcm d e : ℝ)| ≤ 1) :
    finiteSieveSquareSum A D w ≤
      Y*finiteSieveEnergy D w+(∑ d ∈ D, |w d|)^2 := by
  rw [finiteSieveSquareSum_eq_rows]
  have hmain :
      (∑ d ∈ D, ∑ e ∈ D, Y*(w d*w e/(Nat.lcm d e : ℝ))) =
        Y*finiteSieveEnergy D w := by
    unfold finiteSieveEnergy
    simp only [Finset.mul_sum]
  have herr :
      (∑ d ∈ D, ∑ e ∈ D, |w d|*|w e|) = (∑ d ∈ D, |w d|)^2 := by
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.mul_sum]
  calc
    _ ≤ ∑ d ∈ D, ∑ e ∈ D, (Y*(w d*w e/(Nat.lcm d e : ℝ))+|w d|*|w e|) := by
      apply Finset.sum_le_sum
      intro d hd
      apply Finset.sum_le_sum
      intro e he
      have ha := le_abs_self (w d*w e*(sieveRowCount A d e-Y/(Nat.lcm d e : ℝ)))
      simp only [abs_mul] at ha
      have hb : w d*w e*(sieveRowCount A d e-Y/(Nat.lcm d e : ℝ)) ≤ |w d|*|w e| := by
        calc
          _ ≤ |w d|*|w e|*|sieveRowCount A d e-Y/(Nat.lcm d e : ℝ)| := ha
          _ ≤ |w d|*|w e|*1 :=
            mul_le_mul_of_nonneg_left (hrow d hd e he) (by positivity)
          _ = _ := by ring
      calc
        _ = Y*(w d*w e/(Nat.lcm d e : ℝ))+
              w d*w e*(sieveRowCount A d e-Y/(Nat.lcm d e : ℝ)) := by ring
        _ ≤ _ := add_le_add_left hb _
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      rw [hmain,herr]

/-- Every prime larger than the sieve cutoff contributes exactly one
to the square majorant. -/
theorem largePrime_card_le_squareSum (A D : Finset ℕ) (w : ℕ → ℝ) (z : ℕ)
    (hD : ∀ d ∈ D, 1 ≤ d ∧ d ≤ z) (h1 : 1 ∈ D) (hw : w 1 = 1) :
    (((A.filter (fun n => Nat.Prime n ∧ z<n)).card) : ℝ) ≤
      finiteSieveSquareSum A D w := by
  classical
  let S := A.filter (fun n => Nat.Prime n ∧ z<n)
  let f : ℕ → ℝ := fun n => (∑ d ∈ D, if d ∣ n then w d else 0)^2
  have hone : ∀ n ∈ S, f n = 1 := by
    intro n hn
    have h := (Finset.mem_filter.mp hn).2
    have hn' : Nat.Prime n := h.1
    have hz' : z<n := h.2
    dsimp [f]
    rw [Finset.sum_eq_single 1]
    · simp [hw]
    · intro d hd hd1
      have hnd : ¬ d ∣ n := by
        intro hdn
        obtain he | he := hn'.eq_one_or_self_of_dvd d hdn
        · exact hd1 he
        · have hz'' := (hD d hd).2
          omega
      simp [hnd]
    · intro hnot
      exact (hnot h1).elim
  change (S.card : ℝ) ≤ ∑ n ∈ A, f n
  calc
    _ = ∑ n ∈ S, f n := by
      rw [show (∑ n ∈ S, f n) = ∑ _n ∈ S, (1 : ℝ) from Finset.sum_congr rfl hone,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)

/-- The progression whose prime count is required by the Collatz transfer. -/
def dyadicProgression (X t r : ℕ) : Finset ℕ :=
  (starts X).filter (fun n => n % (2^t) = r)

def dyadicClassCount (X t r : ℕ) : ℕ :=
  ((primesUpTo X).filter (fun p => p % (2^t) = r)).card

/-- An exact finite bound given the row-count and main-energy lemmas.
Those two premises are mathematical obligations, not admitted axioms. -/
theorem dyadicClassCount_le_square_budget (X t r z : ℕ) (hz : 1≤z)
    (hrow : ∀ d ∈ oddSquarefreeDivisors z, ∀ e ∈ oddSquarefreeDivisors z,
      |sieveRowCount (dyadicProgression X t r) d e -
        ((X : ℝ)/(2 : ℝ)^t)/(Nat.lcm d e : ℝ)| ≤ 1)
    (henergy : finiteSieveEnergy (oddSquarefreeDivisors z) (oddSquarefreeWeight z) ≤
      (oddSquarefreeHarmonic z)⁻¹) :
    (dyadicClassCount X t r : ℝ) ≤
      (z : ℝ)+((X : ℝ)/(2 : ℝ)^t)*(oddSquarefreeHarmonic z)⁻¹+(z : ℝ)^4 := by
  classical
  let A := dyadicProgression X t r
  let S := A.filter (fun n => Nat.Prime n ∧ z<n)
  let P := (primesUpTo X).filter (fun p => p%(2^t)=r)
  have hsub : P ⊆ starts z ∪ S := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hprime := Finset.mem_filter.mp hp'.1
    have hstart := Finset.mem_Icc.mp hprime.1
    by_cases h : p≤z
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_Icc.mpr ⟨hstart.1,h⟩))
    · apply Finset.mem_union.mpr
      right
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hprime.1,hp'.2⟩,hprime.2,by omega⟩
  have hP : P.card ≤ z+S.card := by
    calc
      _ ≤ (starts z ∪ S).card := Finset.card_le_card hsub
      _ ≤ (starts z).card+S.card := Finset.card_union_le _ _
      _ = _ := by rw [starts_card]
  have hS := largePrime_card_le_squareSum A (oddSquarefreeDivisors z)
    (oddSquarefreeWeight z) z (fun _ hd => mem_oddSquarefreeDivisors_bounds hd)
    (one_mem_oddSquarefreeDivisors z hz) (oddSquarefreeWeight_one z hz)
  have hQ := finiteSieveSquareSum_le_energy A (oddSquarefreeDivisors z)
    (oddSquarefreeWeight z) ((X : ℝ)/(2 : ℝ)^t) hrow
  have hW := oddSquarefreeWeight_l1_le z hz
  have hW0 : 0 ≤ ∑ d ∈ oddSquarefreeDivisors z, |oddSquarefreeWeight z d| :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hW2 : (∑ d ∈ oddSquarefreeDivisors z, |oddSquarefreeWeight z d|)^2 ≤ (z : ℝ)^4 := by
    calc
      _ ≤ ((z : ℝ)^2)^2 := by gcongr
      _ = _ := by ring
  change (P.card : ℝ) ≤ _
  calc
    _ ≤ (z : ℝ)+(S.card : ℝ) := by exact_mod_cast hP
    _ ≤ (z : ℝ)+finiteSieveSquareSum A (oddSquarefreeDivisors z) (oddSquarefreeWeight z) :=
      add_le_add_left hS _
    _ ≤ (z : ℝ)+(((X : ℝ)/(2 : ℝ)^t)*
        finiteSieveEnergy (oddSquarefreeDivisors z) (oddSquarefreeWeight z)+
        (∑ d ∈ oddSquarefreeDivisors z, |oddSquarefreeWeight z d|)^2) :=
      add_le_add_left hQ _
    _ ≤ (z : ℝ)+(((X : ℝ)/(2 : ℝ)^t)*(oddSquarefreeHarmonic z)⁻¹+(z : ℝ)^4) :=
      add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left henergy (by positivity)) hW2) _
    _ = _ := by ring

end AttackOnCollatz
