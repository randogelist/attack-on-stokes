import PrimeRows
import M149Samples
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section
namespace M149.Anchored
open MeasureTheory Real GPArithmetic.M40.RR Set DirichletCharacter
open scoped Classical
open M149Samples UniversalRR TheEndOfRH
open Secondgen.Admission.OddURH.GrandReadout

variable {q : ℕ} [NeZero q]
abbrev Atoms (q : ℕ) [NeZero q] := (χ : DirichletCharacter ℂ q) × (centeredData (inducing χ)).Root
def mult (i : Atoms q) : ℝ := copies (inducing i.1) i.2
def ordinate (i : Atoms q) : ℝ := i.2.val.im
def kernelTerm (s : ℝ) (i : Atoms q) := mult i * poisson s (ordinate i)

theorem mult_pos (i : Atoms q) : 0 ≤ mult i := by
  unfold mult copies
  split <;> positivity

theorem term_pos {s : ℝ} (hs : 1 ≤ s) (i : Atoms q) : 0 ≤ kernelTerm s i := by
  have hh : 0 < s - 1/2 := by linarith
  exact mul_nonneg (mult_pos i) (by unfold poisson; positivity)

theorem term_sum (h : DirichletLZerosOnLine) (q : ℕ) [NeZero q] {s : ℝ} (hs : 1 < s) :
    HasSum (kernelTerm (q := q) s) (level q s) := by
  have hp := term_pos (q := q) hs.le
  have hm : Summable (kernelTerm (q := q) s) :=
    (summable_sigma_of_nonneg hp).mpr ⟨fun χ => (weighted h (inducing χ) hs).summable,
      (hasSum_fintype _).summable⟩
  have ee : ∑' i : Atoms q, kernelTerm s i = level q s := by
    rw [hm.tsum_sigma,tsum_fintype]
    rfl
  exact ee ▸ hm.hasSum

theorem first_le (i : Atoms q) : kernelTerm 1 i ≤ 3 * kernelTerm 2 i := by
  unfold kernelTerm
  rw [mul_left_comm (3:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (mult_pos i)
  unfold poisson
  have hp := sq_nonneg (ordinate i)
  norm_num
  field_simp
  nlinarith

theorem first_sum (h : DirichletLZerosOnLine) (q : ℕ) [NeZero q] :
    HasSum (kernelTerm (q := q) 1) (level q 1) := by
  have hm := Summable.of_nonneg_of_le (term_pos (q := q) le_rfl) first_le
    ((term_sum h q (show (1:ℝ)<2 by norm_num)).mul_left 3).summable
  have ee : ∑' i : Atoms q, kernelTerm 1 i = level q 1 := by
    rw [hm.tsum_sigma,tsum_fintype]
    rfl
  exact ee ▸ hm.hasSum

theorem first_bound (h : DirichletLZerosOnLine) (q : ℕ) [NeZero q] :
    0 ≤ level q 1 ∧ level q 1 ≤ 3*level q 2 := by
  have hs := first_sum h q
  exact ⟨hasSum_le (term_pos le_rfl) hasSum_zero hs,
    hasSum_le first_le hs ((term_sum h q (by norm_num : (1:ℝ) < 2)).mul_left 3)⟩

def Y (q : ℕ) [NeZero q] (x : ℝ) := ∑' i : Atoms q, mult i * wave (ordinate i) x
def Z (q : ℕ) [NeZero q] (y : ℝ) := y^3 * Y q y⁻¹

theorem single_bound (i : Atoms q) {x : ℝ} (hx : 0 ≤ x) :
    ‖mult i * wave (ordinate i) x‖ ≤ (x * √x) * (2 * kernelTerm 2 i) := by
  rw [norm_mul, Real.norm_eq_abs (mult i), abs_of_nonneg (mult_pos i)]
  refine (mul_le_mul_of_nonneg_left (wave_le _ hx) (mult_pos i)).trans_eq ?_
  unfold kernelTerm GPArithmetic.M40.RR.weight
  ring

theorem Y_bound (h : DirichletLZerosOnLine) (q : ℕ) [NeZero q] {x : ℝ} (hx : 0 ≤ x) :
    |Y q x| ≤ (x * √x) * (2 * level q 2) := by
  have hs := ((term_sum h q (show (1:ℝ)<2 by norm_num)).mul_left 2).mul_left (x * √x)
  have he := fun i : Atoms q => single_bound i hx
  have hz : Summable (fun i : Atoms q => mult i * wave (ordinate i) x) :=
    Summable.of_norm_bounded hs.summable he
  rw [Y, ← Real.norm_eq_abs, ← hs.tsum_eq]
  exact (norm_tsum_le_tsum_norm hz.norm).trans (hz.norm.tsum_le_tsum he hs.summable)

theorem Z_bound (h : DirichletLZerosOnLine) (q : ℕ) [NeZero q] (y : ℝ) (hy : 8 ≤ y) :
    |Z q y| ≤ mass y * (2 * level q 2) := by
  have yp : 0 < y := by linarith
  rw [Z, abs_mul, abs_of_nonneg (by positivity : 0 ≤ y^3)]
  refine (mul_le_mul_of_nonneg_left (Y_bound h q (inv_nonneg.mpr yp.le)) (by positivity)).trans_eq ?_
  rw [Real.sqrt_inv,mass]
  have hp : 0 < √y := by positivity
  field_simp
  rw [Real.sq_sqrt yp.le]

theorem spectral_test (h : DirichletLZerosOnLine) (q : ℕ) [NeZero q] (n : ℕ) :
    test (row (Z q)) n (level q (sN n)/(sN n*(sN n+1)) + level q 1/sN n - level q 2/(sN n+1)) := by
  letI : ∀ χ : DirichletCharacter ℂ q, Countable (centeredData (inducing χ)).Root :=
    fun χ => (centeredData (inducing χ)).countable
  have hs := term_sum h q (show 1 < sN n by unfold sN; linarith [Nat.cast_nonneg (α := ℝ) n])
  have ht := term_sum h q (show (1:ℝ)<2 by norm_num)
  have he := ((hs.div_const (sN n*(sN n+1))).add ((first_sum h q).div_const (sN n))).sub
    (ht.div_const (sN n+1))
  have hsum : HasSum (fun i : Atoms q => mult i * GPArithmetic.M40.RR.sample (sN n) (ordinate i))
      (level q (sN n)/(sN n*(sN n+1)) + level q 1/sN n - level q 2/(sN n+1)) := by
    apply he.congr_fun
    intro i
    unfold GPArithmetic.M40.RR.sample kernelTerm
    ring
  have hb (i : Atoms q) (x : ℝ) (hx : x ∈ unitI) :
      ‖mult i * wave (ordinate i) x‖ ≤ 2 * kernelTerm 2 i := by
    apply (single_bound i hx.1).trans
    have H := Real.sqrt_le_sqrt hx.2
    rw [Real.sqrt_one] at H
    exact mul_le_of_le_one_left (mul_nonneg (by norm_num) (term_pos (by norm_num) i))
      (mul_le_one₀ hx.2 (Real.sqrt_nonneg _) H)
  have hw (i : Atoms q) : test (wave (ordinate i)) n (GPArithmetic.M40.RR.sample (sN n) (ordinate i)) :=
    ⟨(wave_continuous _).continuousOn,moment_wave _ _⟩
  apply (test.series (fun i => (hw i).scale (mult i)) (ht.mul_left 2).summable hb hsum).change _ rfl
  intro x hx
  change x^3 * ((x⁻¹)^3 * Y q (x⁻¹)⁻¹) = Y q x
  rw [inv_inv]
  rcases hx.1.eq_or_lt with heq|hp
  · subst x
    have := Y_bound h q (le_refl 0)
    simp at this
    simp [this]
  · field_simp

#print axioms spectral_test
end M149.Anchored
end
