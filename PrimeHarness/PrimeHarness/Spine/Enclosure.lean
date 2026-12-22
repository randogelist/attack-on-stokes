import PrimeHarness.Spine.Rounding

/-!
The approximation interface allows an integer numerator for M times a code
value, with a positive denominator and a strict error below 1/4.
-/
set_option autoImplicit false

namespace PrimeHarness

/-- Round n/D, resolving half-integer ties toward the larger integer.
Euclidean division also handles negative numerators. -/
def roundRatio (D n : ℤ) : ℤ := (2*n + D) / (2*D)

theorem roundRatio_bounds (D n : ℤ) (hd : 0 < D) :
    2*n - D < 2*D * roundRatio D n ∧ 2*D * roundRatio D n ≤ 2*n + D := by
  have hp : 0 < 2*D := by omega
  have h := Int.emod_add_mul_ediv (2*n + D) (2*D)
  have hl := Int.emod_nonneg (2*n + D) hp.ne'
  have hu := Int.emod_lt_of_pos (2*n + D) hp
  unfold roundRatio
  constructor <;> linarith only [h, hl, hu]

theorem roundRatio_close (D n : ℤ) (x : ℝ) (hd : 0 < D)
    (h : |(n : ℝ) - (D : ℝ) * x| < (D : ℝ) / 4) :
    |(roundRatio D n : ℝ) - x| < (3 : ℝ) / 4 := by
  have hd' : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hd
  obtain ⟨hl, hu⟩ := roundRatio_bounds D n hd
  have hl' : 2*(n : ℝ) - D < 2*(D : ℝ) * (roundRatio D n : ℝ) := by exact_mod_cast hl
  have hu' : 2*(D : ℝ) * (roundRatio D n : ℝ) ≤ 2*(n : ℝ) + D := by exact_mod_cast hu
  obtain ⟨h₁, h₂⟩ := abs_lt.mp h
  apply abs_lt.mpr
  constructor
  · by_contra! hb
    have hc := mul_le_mul_of_nonneg_left hb hd'.le
    rw [mul_sub] at hc
    linarith only [hc, hl', h₁]
  · by_contra! hb
    have hc := mul_le_mul_of_nonneg_left hb hd'.le
    rw [mul_sub] at hc
    linarith only [hc, hu', h₂]

/-- Supply integer data by level and modulus. Bounds are needed only for M ≥ 2. -/
structure Enclosure {ι : ℕ → Type*} (v : (d : ℕ) → ι d → ℝ) where
  scale : ℕ → ℕ → ℤ
  num : (d : ℕ) → ℕ → ι d → ℤ
  pos : ∀ d M, 2 ≤ M → 0 < scale d M
  error : ∀ d M, 2 ≤ M → ∀ a : ι d,
    |(num d M a : ℝ) - (scale d M : ℝ) * ((M : ℝ) * v d a)| < (scale d M : ℝ) / 4

def Enclosure.rounding {ι : ℕ → Type*} {v : (d : ℕ) → ι d → ℝ}
    (E : Enclosure v) : Rounding v where
  row d M a := roundRatio (E.scale d M) (E.num d M a)
  close d M hm a :=
    roundRatio_close (E.scale d M) (E.num d M a) ((M : ℝ) * v d a)
      (E.pos d M hm) (E.error d M hm a)

end PrimeHarness
