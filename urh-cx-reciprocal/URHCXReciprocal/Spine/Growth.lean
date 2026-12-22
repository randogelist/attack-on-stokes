import URHCXReciprocal.Spine.Signal

set_option autoImplicit false
noncomputable section
namespace URHCXSpine.Reciprocal

/-!
Separate the exact, untruncated Taylor coefficients from the coded statistic.
The input to the growth lemmas is per row. It does not mention a packet,
a family of marks, or the conclusion UNIVERSAL_RH.
-/

/-- In an actual realization, exactCoeff q is the degree 3q coefficient of
the corrected meromorphic quotient at the center selected in Signal.
The tail bound must follow from the Euler germ and Cauchy's estimate. -/
structure Expansion (t : Test) where
  exactCoeff : ℕ → ℂ
  cutoff : ℕ
  tail : ∀ q : ℕ, cutoff ≤ q →
    |(coeff t q).re - (exactCoeff q).re| ≤ 1 ∧
    |(coeff t q).im - (exactCoeff q).im| ≤ 1

variable {t : Test}

/-- A pole in the right half-strip forces late exponential growth.
The direction is used only when the target order exceeds the reference. -/
def PoleGrowth (a : Expansion t) : Prop :=
  (∃ z, Right z ∧ t.refOrd z < t.newOrd z) →
    ∃ d Q : ℕ, 0 < d ∧ ∀ q : ℕ, Q ≤ q →
      2 * (4 : ℝ)^(q/d) + 16 < mass (a.exactCoeff q)

/-- Regularity implies a separate subexponential bound on each row.
This direction requires the boundary and exterior nonvanishing data too. -/
def RegularGrowth (a : Expansion t) : Prop :=
  NoZero t.newOrd → ∀ d : ℕ, 0 < d → ∃ Q : ℕ,
    ∀ q : ℕ, Q ≤ q → mass (a.exactCoeff q) ≤ (2 : ℝ)^(q/d)

def Detects (t : Test) : Prop :=
  (∃ z, Right z ∧ t.refOrd z < t.newOrd z) →
    ∃ d Q : ℕ, 0 < d ∧ ∀ q : ℕ, Q ≤ q → 4^(q/d) < energy t q

def Quiet (t : Test) : Prop :=
  ∀ h : ℕ, 0 < h → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    h * energy t (h*k) ≤ 4^k

theorem detects_of_pole (a : Expansion t) (codes : Rounded t)
    (growth : PoleGrowth a) : Detects t := by
  intro excess
  obtain ⟨d, Q, hd, large⟩ := growth excess
  refine ⟨d, Q + a.cutoff + 1, hd, ?_⟩
  intro q hq
  have tail := a.tail q (by omega)
  have bound := (mass_comparison codes (show 1 ≤ q by omega) tail.1 tail.2).2
  have realBound : (4 : ℝ)^(q/d) < (energy t q : ℝ) := by
    linarith only [large q (by omega), bound]
  exact_mod_cast realBound

theorem next_le_pow_two (k : ℕ) : k + 1 ≤ 2^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    omega

theorem quiet_of_regular (a : Expansion t) (codes : Rounded t)
    (growth : RegularGrowth a) (good : NoZero t.newOrd) : Quiet t := by
  intro h hh
  obtain ⟨Q, small⟩ := growth good h hh
  refine ⟨Q + a.cutoff + 18*h + 1, ?_⟩
  intro k hk
  have kq : k ≤ h*k := by simpa using Nat.mul_le_mul_right k (show 1 ≤ h from hh)
  have tail := a.tail (h*k) (by omega)
  have bound := (mass_comparison codes (show 1 ≤ h*k by omega) tail.1 tail.2).1
  have slow := small (h*k) (by omega)
  have div : h*k/h = k := by
    rw [Nat.mul_comm h k, Nat.mul_div_cancel _ hh]
  rw [div] at slow
  have r : (energy t (h*k) : ℝ) ≤ 2 * (2 : ℝ)^k + 16 := by
    linarith only [bound, slow]
  have en : energy t (h*k) ≤ 2 * 2^k + 16 := by exact_mod_cast r
  have p := next_le_pow_two k
  calc
    h * energy t (h*k) ≤ h * (18 * 2^k) :=
      Nat.mul_le_mul_left h (by omega)
    _ = (18*h) * 2^k := by ring
    _ ≤ 2^k * 2^k := Nat.mul_le_mul_right _ (by omega)
    _ = 4^k := by rw [← mul_pow] <;> norm_num

end URHCXSpine.Reciprocal
end
