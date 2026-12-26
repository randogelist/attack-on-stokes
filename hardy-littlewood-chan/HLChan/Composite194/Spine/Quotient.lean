import HLChan.Composite194.Spine.Norm

/-!
Clear the reduced rational denominator independently in each square-length
box. The energy includes the ordering factor and is nonnegative, so taking
the natural absolute value of the numerator preserves its real value.
-/

set_option autoImplicit false

namespace MasterPackage.HardyLittlewood.Composite194

def QuotientBound (k : ℕ) (F : ℕ → ℕ → ℚ) : Prop :=
  IntegerBound (fun t B => (F t B).num.natAbs)
    (fun t B => (F t B).den * t ^ 2 * B ^ k)

private theorem num_abs_div_den (q : ℚ) (hq : 0 ≤ (q : ℝ)) :
    (q.num.natAbs : ℝ) / (q.den : ℝ) = (q : ℝ) := by
  have hd : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  rw [Rat.cast_def] at hq ⊢
  have hn := (le_div_iff₀ hd).mp hq
  rw [zero_mul] at hn
  have hz : 0 ≤ q.num := by exact_mod_cast hn
  have hc : (q.num.natAbs : ℝ) = (q.num : ℝ) := by
    simpa only [Int.cast_natCast] using
      congrArg (fun z : ℤ => (z : ℝ)) (Int.natAbs_of_nonneg hz)
  rw [hc]

private theorem quotient_ineq {k t B : ℕ} (q : ℚ) (v : Row)
    (hq : (q : ℝ) = mass k B v) (ht : 2 ≤ t) (hB : 1 ≤ B) (C ε : ℝ) :
    (q.num.natAbs : ℝ) / ((q.den * t ^ 2 * B ^ k : ℕ) : ℝ) ≤
        C * ((t : ℝ) ^ 2) ^ ε ↔
      mass k B v ≤ C * ((t : ℝ) ^ 2) ^ (1 + ε) * (B : ℝ) ^ k := by
  have ht' : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hB' : 0 < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hq' : 0 ≤ (q : ℝ) := by rw [hq]; exact mass_nonneg k B v
  simp only [Nat.cast_mul, Nat.cast_pow]
  rw [div_mul_eq_div_div, div_mul_eq_div_div, num_abs_div_den q hq', hq,
      div_le_iff₀ (pow_pos hB' k), div_le_iff₀ (pow_pos ht' 2),
      Real.rpow_add (pow_pos ht' 2) 1 ε, Real.rpow_one]
  rw [show C * ((t : ℝ) ^ 2) ^ ε * (B : ℝ) ^ k * (t : ℝ) ^ 2 =
      C * ((t : ℝ) ^ 2 * ((t : ℝ) ^ 2) ^ ε) * (B : ℝ) ^ k by ring]

/-- Passing between a rational energy and the grid estimate preserves
the uniform constant and threshold for each exponent. -/
theorem quotient_iff_grid {k : ℕ} (F : ℕ → ℕ → ℚ) (u : ArrayRow)
    (h : ∀ t B : ℕ, 2 ≤ t → 1 ≤ B → (F t B : ℝ) = mass k B (u t B)) :
    QuotientBound k F ↔ GridAt k u := by
  have hd : ∀ t B : ℕ, 2 ≤ t → 1 ≤ B → 0 < (F t B).den * t ^ 2 * B ^ k := by
    intro t B ht hB
    have ht' : 0 < t := by omega
    have hB' : 0 < B := hB
    exact Nat.mul_pos (Nat.mul_pos (F t B).den_pos (pow_pos ht' 2)) (pow_pos hB' k)
  rw [QuotientBound, integerBound_iff _ _ hd]
  constructor
  · intro hq ε he
    obtain ⟨C, hC, n, hu⟩ := hq ε he
    refine ⟨C, hC, n, ?_⟩
    intro t hn ht B hB hb hdB
    exact (quotient_ineq (F t B) (u t B) (h t B ht hB) ht hB C ε).mp
      (hu t hn ht B hB hb hdB)
  · intro hg ε he
    obtain ⟨C, hC, n, hu⟩ := hg ε he
    refine ⟨C, hC, n, ?_⟩
    intro t hn ht B hB hb hdB
    exact (quotient_ineq (F t B) (u t B) (h t B ht hB) ht hB C ε).mpr
      (hu t hn ht B hB hb hdB)

end MasterPackage.HardyLittlewood.Composite194
