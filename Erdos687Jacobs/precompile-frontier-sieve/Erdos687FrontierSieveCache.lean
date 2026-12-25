import Mathlib

/-!
# A finite Selberg upper bound

Each row chooses its own universe, tests and coefficients.  The normalization
is required only on the hits.  The signed quadratic expansion is exact, so
one may bound its error either after summation or term by term.
-/

namespace FrontierPrime

noncomputable section

/-- Linear combination of the tests at one integer. -/
def sieveWeight (D : Finset ℕ) (w : ℕ → ℝ) (A : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ D, w d * A d n

/-- The quadratic form of an ordered pair of indices. -/
def sieveForm (D : Finset ℕ) (w : ℕ → ℝ) (G : ℕ → ℕ → ℝ) : ℝ :=
  ∑ d ∈ D, ∑ e ∈ D, w d * w e * G d e

/-- A sufficient error budget when only pointwise estimates are available. -/
def sieveError (D : Finset ℕ) (w : ℕ → ℝ) (err : ℕ → ℕ → ℝ) : ℝ :=
  ∑ d ∈ D, ∑ e ∈ D, |w d| * |w e| * |err d e|

theorem sieveWeight_sq (D : Finset ℕ) (w : ℕ → ℝ) (A : ℕ → ℕ → ℝ) (n : ℕ) :
    (sieveWeight D w A n) ^ 2 =
      ∑ d ∈ D, ∑ e ∈ D, w d * w e * (A d n * A e n) := by
  unfold sieveWeight
  rw [pow_two, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro d _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro e _
  ring

theorem sieve_hits_le {T Ω D : Finset ℕ} {w : ℕ → ℝ} {A : ℕ → ℕ → ℝ}
    (hT : T ⊆ Ω) (hunit : ∀ n ∈ T, sieveWeight D w A n = 1) :
    (T.card : ℝ) ≤ ∑ n ∈ Ω, (sieveWeight D w A n) ^ 2 := by
  calc
    (T.card : ℝ) = ∑ _n ∈ T, (1 : ℝ) := by simp
    _ = ∑ n ∈ T, (sieveWeight D w A n) ^ 2 := by
      refine Finset.sum_congr rfl ?_
      intro n hn
      rw [hunit n hn, one_pow]
    _ ≤ ∑ n ∈ Ω, (sieveWeight D w A n) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ => sq_nonneg _)

theorem sieve_square_sum (Ω D : Finset ℕ) (w : ℕ → ℝ) (A : ℕ → ℕ → ℝ)
    (Y : ℝ) (g err : ℕ → ℕ → ℝ)
    (hmom : ∀ d ∈ D, ∀ e ∈ D,
      (∑ n ∈ Ω, A d n * A e n) = Y * g d e + err d e) :
    (∑ n ∈ Ω, (sieveWeight D w A n) ^ 2) =
      Y * sieveForm D w g + sieveForm D w err := by
  calc
    _ = ∑ n ∈ Ω, ∑ d ∈ D, ∑ e ∈ D, w d * w e * (A d n * A e n) := by
      simp only [sieveWeight_sq]
    _ = ∑ d ∈ D, ∑ e ∈ D, ∑ n ∈ Ω, w d * w e * (A d n * A e n) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro d _
      rw [Finset.sum_comm]
    _ = ∑ d ∈ D, ∑ e ∈ D, (Y * (w d * w e * g d e) + w d * w e * err d e) := by
      refine Finset.sum_congr rfl ?_
      intro d hd
      refine Finset.sum_congr rfl ?_
      intro e he
      rw [← Finset.mul_sum, hmom d hd e he]
      ring
    _ = Y * sieveForm D w g + sieveForm D w err := by
      simp only [sieveForm, Finset.mul_sum, Finset.sum_add_distrib]

private theorem sieve_abs_sum_le (D : Finset ℕ) (f : ℕ → ℝ) :
    |∑ d ∈ D, f d| ≤ ∑ d ∈ D, |f d| := by
  simpa only [Real.norm_eq_abs] using (norm_sum_le D f)

theorem abs_sieveForm_le_sieveError (D : Finset ℕ) (w : ℕ → ℝ)
    (err : ℕ → ℕ → ℝ) :
    |sieveForm D w err| ≤ sieveError D w err := by
  unfold sieveForm sieveError
  refine (sieve_abs_sum_le D _).trans ?_
  refine Finset.sum_le_sum ?_
  intro d _
  simpa only [abs_mul] using
    (sieve_abs_sum_le D (fun e => w d * w e * err d e))

/-- Majorants for the coefficients and the pair errors give an explicit
budget.  Their nonnegativity follows from the hypotheses on the index set. -/
theorem sieveError_le_of_majorants {D : Finset ℕ} {w W : ℕ → ℝ}
    {err E : ℕ → ℕ → ℝ}
    (hw : ∀ d ∈ D, |w d| ≤ W d)
    (he : ∀ d ∈ D, ∀ e ∈ D, |err d e| ≤ E d e) :
    sieveError D w err ≤ sieveForm D W E := by
  unfold sieveError sieveForm
  refine Finset.sum_le_sum ?_
  intro d hd
  refine Finset.sum_le_sum ?_
  intro e hmem
  have hd0 : 0 ≤ W d := (abs_nonneg _).trans (hw d hd)
  have he0 : 0 ≤ W e := (abs_nonneg _).trans (hw e hmem)
  exact mul_le_mul (mul_le_mul (hw d hd) (hw e hmem) (abs_nonneg _) hd0)
    (he d hd e hmem) (abs_nonneg _) (mul_nonneg hd0 he0)

theorem selberg_upper_bound {T Ω D : Finset ℕ} {w : ℕ → ℝ}
    {A g err : ℕ → ℕ → ℝ} {Y main remainder : ℝ}
    (hT : T ⊆ Ω) (hunit : ∀ n ∈ T, sieveWeight D w A n = 1)
    (hmom : ∀ d ∈ D, ∀ e ∈ D,
      (∑ n ∈ Ω, A d n * A e n) = Y * g d e + err d e)
    (hY : 0 ≤ Y) (hmain : sieveForm D w g ≤ main)
    (herr : |sieveForm D w err| ≤ remainder) :
    (T.card : ℝ) ≤ Y * main + remainder := by
  calc
    (T.card : ℝ) ≤ ∑ n ∈ Ω, (sieveWeight D w A n) ^ 2 :=
      sieve_hits_le hT hunit
    _ = Y * sieveForm D w g + sieveForm D w err :=
      sieve_square_sum Ω D w A Y g err hmom
    _ ≤ Y * main + remainder :=
      add_le_add (mul_le_mul_of_nonneg_left hmain hY) ((le_abs_self _).trans herr)

/-- Data for a single finite upper sieve.  The pair moments and budgets
must be supplied separately for each application. -/
structure SieveCertificate (T : Finset ℕ) (bound : ℝ) where
  Ω : Finset ℕ
  D : Finset ℕ
  A : ℕ → ℕ → ℝ
  w : ℕ → ℝ
  Y : ℝ
  g : ℕ → ℕ → ℝ
  err : ℕ → ℕ → ℝ
  main : ℝ
  remainder : ℝ
  subset : T ⊆ Ω
  unit_on_hits : ∀ n ∈ T, sieveWeight D w A n = 1
  pair_moment : ∀ d ∈ D, ∀ e ∈ D,
    (∑ n ∈ Ω, A d n * A e n) = Y * g d e + err d e
  Y_nonneg : 0 ≤ Y
  main_le : sieveForm D w g ≤ main
  error_le : |sieveForm D w err| ≤ remainder
  total_le : Y * main + remainder ≤ bound

theorem SieveCertificate.card_le {T : Finset ℕ} {bound : ℝ}
    (c : SieveCertificate T bound) : (T.card : ℝ) ≤ bound :=
  (selberg_upper_bound c.subset c.unit_on_hits c.pair_moment c.Y_nonneg
    c.main_le c.error_le).trans c.total_le

end

end FrontierPrime
