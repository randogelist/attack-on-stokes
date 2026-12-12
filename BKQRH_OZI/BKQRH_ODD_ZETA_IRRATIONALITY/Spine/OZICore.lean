import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.PrimePairs

/-!
The OZI predicate uses the finite Euler product at each prime, its own
fractional-part phase, and the unweighted average over ALL primes up to X.
The positive row and frequency in the paper are k+1 and b+1 here.
-/

noncomputable section
namespace BKQ
open Filter
open scoped Topology

/-- At j = 0 the factorial modulus is 1. -/
theorem ozi_all_primes (X : ℕ) :
    primeWindow 0 X = (Finset.range (X+1)).filter Nat.Prime := by
  ext p
  simp [primeWindow]

def oziEuler (k p : ℕ) : ℝ :=
  ∏ l ∈ primeWindow 0 p, (1 - 1 / (l : ℝ)^oddOrder k)⁻¹

def oziPhase (k p : ℕ) : ℝ :=
  Int.fract ((p : ℝ)^(k+1) * oziEuler k p)

def oziMean (f : ℕ → ℂ) (X : ℕ) : ℂ :=
  (∑ p ∈ primeWindow 0 X, f p) / ((primeWindow 0 X).card : ℂ)

def oziChar (k b p : ℕ) : ℂ := phaseChar ((b+1 : ℕ) : ℤ) (oziPhase k p)

def oziModel (k b p : ℕ) : ℂ :=
  phaseChar ((b+1 : ℕ) : ℤ) ((p : ℝ)^(k+1) * oddValue k)

def oziMode (k b : ℕ) : ℕ → ℂ := oziMean (oziChar k b)

def oziWeight (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (k+1)

def oziEnergy (X : ℕ) : ℝ :=
  ∑' k : ℕ, oziWeight k * (∑' b : ℕ, oziWeight b * ‖oziMode k b X‖ ^ 2)

/-- The compact OZI zero-limit identity. -/
def OZI : Prop := Tendsto oziEnergy atTop (𝓝 0)

/-- At empty prime windows the convention for division yields zero. -/
theorem oziMode_le (k b X : ℕ) : ‖oziMode k b X‖ ≤ 1 := by
  unfold oziMode oziMean
  rw [norm_div, Complex.norm_natCast]
  by_cases h : (primeWindow 0 X).card = 0
  · rw [h, Nat.cast_zero, div_zero]
    exact zero_le_one
  have hc : (0 : ℝ) < ((primeWindow 0 X).card : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero h
  apply (div_le_iff₀ hc).mpr
  rw [one_mul]
  have hu (p : ℕ) : ‖oziChar k b p‖ = 1 := by
    unfold oziChar phaseChar
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  refine (norm_sum_le _ _).trans ?_
  simp only [hu, Finset.sum_const, nsmul_eq_mul, mul_one, le_refl]

end BKQ
end
