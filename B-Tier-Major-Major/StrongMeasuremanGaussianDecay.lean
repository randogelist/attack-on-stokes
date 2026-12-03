import StrongMeasuremanGaussianCoefficients
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FinCases

/-! Gaussian spectral weights on the two polarizations and sine/cosine
components of the real positive half-lattice. -/

namespace StrongMeasureman.TorusGaussian

private theorem summable_int_gaussian :
    Summable (fun z : ℤ ↦ Real.exp (-(z : ℝ) ^ 2 / 2)) := by
  have hn : Summable (fun n : ℕ ↦ Real.exp (-(n : ℝ) ^ 2 / 2)) := by
    refine (Real.summable_exp_nat_mul_iff.mpr (show (-1 / 2 : ℝ) < 0 by norm_num)).of_nonneg_of_le
      (fun _ ↦ (Real.exp_pos _).le) fun n ↦ Real.exp_monotone ?_
    by_cases hz : n = 0
    · simp [hz]
    · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
      nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (sub_nonneg.mpr h1)]
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor <;> simpa using hn

private theorem summable_lattice_gaussian :
    Summable (fun k : Frequency ↦ Real.exp (-normSq k / 2)) := by
  let f : ℤ → ℝ := fun z ↦ Real.exp (-(z : ℝ) ^ 2 / 2)
  have hf : Summable f := summable_int_gaussian
  have hpos : 0 ≤ f := fun _ ↦ (Real.exp_pos _).le
  have htriple := hf.mul_of_nonneg (hf.mul_of_nonneg hf hpos hpos) hpos
    (fun z ↦ mul_nonneg (hpos z.1) (hpos z.2))
  let coords : Frequency → ℤ × (ℤ × ℤ) := fun k ↦ (k 0, k 1, k 2)
  have hinj : Function.Injective coords := by
    intro k l h
    funext j
    fin_cases j
    · exact congrArg Prod.fst h
    · exact congrArg (fun z : ℤ × (ℤ × ℤ) ↦ z.2.1) h
    · exact congrArg (fun z : ℤ × (ℤ × ℤ) ↦ z.2.2) h
  refine (htriple.comp_injective hinj).congr fun k ↦ ?_
  simp only [Function.comp_apply, coords, f, ← Real.exp_add, normSq, Fin.sum_univ_three]
  congr 1; ring

private theorem summable_index_gaussian :
    Summable (fun j : Index ↦ Real.exp (-normSq j.1.1 / 2)) := by
  have hh : Summable (fun k : HalfLattice ↦ Real.exp (-normSq k.val / 2)) :=
    summable_lattice_gaussian.comp_injective Subtype.val_injective
  have htags : Summable (fun _ : Fin 2 × Bool ↦ (1 : ℝ)) := (hasSum_fintype _).summable
  simpa only [mul_one] using hh.mul_of_nonneg htags (fun _ ↦ (Real.exp_pos _).le)
    (fun _ ↦ zero_le_one)

/-- The polynomial Sobolev weight times the unsquared Gaussian coefficient is summable. -/
theorem summable_sobolev_sigma (m : ℕ) :
    Summable (fun j : Index ↦ (1 + 4 * Real.pi ^ 2 * normSq j.1.1) ^ m *
      Real.exp (-normSq j.1.1)) := by
  let A : ℝ := 1 + 8 * Real.pi ^ 2
  let C : ℝ := A ^ m * (m.factorial : ℝ) * Real.exp 1
  refine (summable_index_gaussian.mul_left C).of_nonneg_of_le ?_ ?_
  · intro j
    have hx : 0 ≤ normSq j.1.1 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    positivity
  · intro j
    let x := normSq j.1.1
    have hx : 0 ≤ x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have ha : 0 ≤ A := by dsimp [A]; positivity
    have hs : 1 + 4 * Real.pi ^ 2 * x ≤ A * (1 + x / 2) := by
      dsimp [A]
      nlinarith [sq_nonneg Real.pi]
    have he := Real.pow_div_factorial_le_exp (1 + x / 2) (show 0 ≤ 1 + x / 2 by positivity) m
    have hfac : (0 : ℝ) < m.factorial := by positivity
    have hp : (1 + x / 2) ^ m ≤ (m.factorial : ℝ) * Real.exp (1 + x / 2) := by
      simpa only [mul_comm (m.factorial : ℝ)] using (div_le_iff₀ hfac).mp he
    calc
      (1 + 4 * Real.pi ^ 2 * x) ^ m * Real.exp (-x)
          ≤ (A * (1 + x / 2)) ^ m * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs m) (Real.exp_pos _).le
      _ ≤ (A ^ m * ((m.factorial : ℝ) * Real.exp (1 + x / 2))) * Real.exp (-x) := by
        rw [mul_pow]
        gcongr
      _ = C * Real.exp (-x / 2) := by
        dsimp [C]
        rw [Real.exp_add]
        have hprod : Real.exp (x / 2) * Real.exp (-x) = Real.exp (-x / 2) := by
          rw [← Real.exp_add]
          congr 1; ring
        rw [← hprod]
        ring

/-- The expected squared Sobolev Fourier coefficients have a finite sum at every order. -/
theorem summable_sobolev_variance (m : ℕ) :
    Summable (fun j : Index ↦ (1 + 4 * Real.pi ^ 2 * normSq j.1.1) ^ m *
      Real.exp (-2 * normSq j.1.1)) := by
  refine (summable_sobolev_sigma m).of_nonneg_of_le ?_ ?_
  · intro j
    have hx : 0 ≤ normSq j.1.1 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    positivity
  · intro j
    have hx : 0 ≤ normSq j.1.1 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact mul_le_mul_of_nonneg_left (Real.exp_monotone (by linarith)) (by positivity)

open MeasureTheory

/-- All squared Sobolev energies are summable on the same full-measure set. -/
theorem ae_all_sobolev_energy :
    ∀ᵐ ω ∂standardLaw, ∀ m : ℕ, Summable (fun j : Index ↦
      (1 + 4 * Real.pi ^ 2 * normSq j.1.1) ^ m * (coefficient j ω) ^ 2) := by
  apply ae_all_iff.mpr
  intro m
  refine ae_summable_weighted_energy _ (fun j ↦ ?_) (summable_sobolev_variance m)
  have hx : 0 ≤ normSq j.1.1 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  positivity

private theorem abs_le_half_scale (a : ℝ) {s : ℝ} (hs : 0 < s) :
    |a| ≤ (s + a ^ 2 / s) / 2 := by
  have h : 2 * |a| * s ≤ s ^ 2 + a ^ 2 := by
    nlinarith [sq_nonneg (|a| - s), sq_abs a]
  have hdiv := (le_div_iff₀ hs).mpr h
  rw [add_div, show s ^ 2 / s = s by field_simp] at hdiv
  linarith

/-- Almost surely the Fourier coefficients are absolutely summable with every
Sobolev polynomial weight, simultaneously for all orders. -/
theorem ae_all_sobolev_abs :
    ∀ᵐ ω ∂standardLaw, ∀ m : ℕ, Summable (fun j : Index ↦
      (1 + 4 * Real.pi ^ 2 * normSq j.1.1) ^ m * |coefficient j ω|) := by
  apply ae_all_iff.mpr
  intro m
  let w (j : Index) := (1 + 4 * Real.pi ^ 2 * normSq j.1.1) ^ m
  have hw (j : Index) : 0 ≤ w j := by
    have hx : 0 ≤ normSq j.1.1 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    dsimp [w]; positivity
  have hσ : Summable (fun j : Index ↦ w j * sigma j.1.1) := summable_sobolev_sigma m
  have htrace : Summable (fun j : Index ↦ w j / sigma j.1.1 * Real.exp (-2 * normSq j.1.1)) := by
    refine hσ.congr fun j ↦ ?_
    rw [← sigma_sq]
    field_simp [(sigma_pos j.1.1).ne']
  have he := ae_summable_weighted_energy (fun j ↦ w j / sigma j.1.1)
    (fun j ↦ div_nonneg (hw j) (sigma_pos _).le) htrace
  filter_upwards [he] with ω hω
  refine ((hσ.add hω).mul_left (1 / 2 : ℝ)).of_nonneg_of_le
    (fun j ↦ mul_nonneg (hw j) (abs_nonneg _)) fun j ↦ ?_
  calc
    w j * |coefficient j ω| ≤ w j * ((sigma j.1.1 + (coefficient j ω) ^ 2 / sigma j.1.1) / 2) :=
      mul_le_mul_of_nonneg_left (abs_le_half_scale _ (sigma_pos _)) (hw j)
    _ = (1 / 2 : ℝ) * (w j * sigma j.1.1 + (w j / sigma j.1.1) * (coefficient j ω) ^ 2) := by
      ring

end StrongMeasureman.TorusGaussian
