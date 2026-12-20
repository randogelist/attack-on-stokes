import FRONTIER_WITNESS.Spine.JetDetChain
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.SuccPred
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.NormNum

/-! Compare the ordered exponential jet determinant to the ordinary Vandermonde.
The multiplicative constant is accumulated one derivative at a time. -/
noncomputable section
namespace FrontierWitness.Jet

open Matrix Set

def volume : ℕ → ℕ
  | 0 => 1
  | n+1 => n.factorial * volume n

def mass : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n+1, a => pivotProd a n * mass n (a+1)

theorem volume_pos (n : ℕ) : 0 < (volume n : ℝ) := by
  induction n with
  | zero => simp [volume]
  | succ n ih =>
    rw [volume, Nat.cast_mul]
    exact mul_pos (by exact_mod_cast Nat.factorial_pos n) ih

theorem factorial_prod (n : ℕ) :
    (∏ i : Fin n, ((i.val : ℝ)+1)) = (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    exact mul_comm _ _

private theorem ordinary_nonneg {n : ℕ} (x : Fin n → ℝ) (hx : Monotone x) :
    0 ≤ (vandermonde x).det := by
  rw [det_vandermonde]
  exact Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ hj =>
    sub_nonneg.mpr (hx (Finset.mem_Ioi.mp hj).le)

private theorem ordinary_slope_det {n : ℕ} (x : Fin n → ℝ) :
    (Matrix.of fun i j : Fin n => ((j.val : ℝ) + 1) * (x i)^j.val).det =
      (n.factorial : ℝ) * (vandermonde x).det := by
  rw [← factorial_prod]
  exact Matrix.det_mul_row (fun j : Fin n => (j.val : ℝ)+1) (vandermonde x)

/-- A positive exponential shift increases the nonnegative determinant after
multiplication by the (positive) reference normalization. -/
private theorem derivative_step {n : ℕ} (a : ℕ) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hm : Monotone x)
    (ih : (mass n (a+1) : ℝ) * (vandermonde x).det ≤
      (volume n : ℝ) * (evaluation (a+1) x).det) :
    (mass (n+1) a : ℝ) *
      (Matrix.of fun i j : Fin n => ((j.val : ℝ) + 1) * (x i)^j.val).det ≤
    (volume (n+1) : ℝ) *
      (Matrix.of fun i j : Fin n => slopeColumn a j.val (x i)).det := by
  let R := ∏ i : Fin n, Real.exp ((rate a 1 : ℝ) * x i)
  have hr : 1 ≤ R := by
    refine Finset.one_le_prod fun i _ => ?_
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonneg (Nat.cast_nonneg _) (hx i))
  have hz : 0 ≤ (volume n : ℝ) * (evaluation (a+1) x).det :=
    (mul_nonneg (Nat.cast_nonneg _) (ordinary_nonneg x hm)).trans ih
  have hc := ih.trans (le_mul_of_one_le_left hz hr)
  have hd := mul_le_mul_of_nonneg_left hc
    (show 0 ≤ (pivotProd a n : ℝ) * n.factorial from
      mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  rw [ordinary_slope_det, slope_det, mass, volume, Nat.cast_mul, Nat.cast_mul]
  dsimp only [R] at hd
  linarith only [hd]

/-- Comparison for every tail length, including offsets inside a repeated block. -/
theorem evaluation_lower {n : ℕ} (a : ℕ) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hm : Monotone x) :
    (mass n a : ℝ) * (vandermonde x).det ≤ (volume n : ℝ) * (evaluation a x).det := by
  induction n generalizing a with
  | zero => simp [mass, volume]
  | succ n ih =>
    let f : ℝ → Fin n → ℝ := fun t j => t ^ (j.val+1)
    let f' : ℝ → Fin n → ℝ := fun t j => ((j.val : ℝ)+1) * t^j.val
    let g : ℝ → Fin n → ℝ := fun t j => basis a (j.val+1) t
    let g' : ℝ → Fin n → ℝ := fun t j => slopeColumn a j.val t
    have hf (t : ℝ) : HasDerivAt f (f' t) t := by
      apply hasDerivAt_pi.mpr
      intro j
      simpa only [f, f', Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
        using hasDerivAt_pow (j.val+1) t
    have hg (t : ℝ) : HasDerivAt g (g' t) t :=
      hasDerivAt_pi.mpr fun j => basis_diff a j.val t
    rw [first_column_one (vandermonde x) (by intro i; simp [vandermonde_apply]),
      first_column_one (evaluation a x) (by intro i; simp [evaluation, basis_zero])]
    refine compare_increments (fun i : Fin n => x i.castSucc) (fun i : Fin n => x i.succ)
      (fun i => hm (Fin.castSucc_le_succ i)) f f' g g' hf hg (mass (n+1) a) (volume (n+1)) ?_
    intro z hz
    have hz0 (i : Fin n) : 0 ≤ z i := (hx i.castSucc).trans (hz i).1
    have hzm : Monotone z := by
      intro i j hij
      rcases hij.eq_or_lt with he|hl
      · exact le_of_eq (congrArg z he)
      · have ho : i.succ ≤ j.castSucc := Fin.succ_le_castSucc_iff.mpr hl
        exact (hz i).2.trans ((hm ho).trans (hz j).1)
    exact derivative_step a z hz0 hzm (ih (a+1) z hz0 hzm)

/-- The powers of 24 contributed by the row separation. -/
def gridDen : ℕ → ℕ
  | 0 => 1
  | n+1 => 24^n * gridDen n

theorem grid_prod (n : ℕ) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((j.val : ℝ)-i.val)/24) =
    (volume n : ℝ)/(gridDen n : ℝ) := by
  induction n with
  | zero => simp [volume, gridDen]
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.prod_Ioi_zero]
    simp only [Fin.prod_Ioi_succ, Fin.val_succ, Fin.val_zero, Nat.cast_zero, Nat.cast_add,
      Nat.cast_one, sub_zero, add_sub_add_right_eq_sub, ih]
    rw [Finset.prod_div_distrib, factorial_prod, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, volume, gridDen, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
    simp only [Nat.cast_ofNat]
    exact div_mul_div_comm _ _ _ _

theorem ordinary_gap {n : ℕ} (x : Fin n → ℝ)
    (hgap : ∀ i j : Fin n, i < j → ((j.val : ℝ) - i.val)/24 ≤ x j - x i) :
    (volume n : ℝ)/(gridDen n : ℝ) ≤ (vandermonde x).det := by
  have hn (i j : Fin n) (h : i < j) : 0 ≤ ((j.val : ℝ) - i.val)/24 :=
    div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (show i.val ≤ j.val from h.le))) (by norm_num)
  rw [← grid_prod, det_vandermonde]
  refine Finset.prod_le_prod (fun i _ => Finset.prod_nonneg
      fun j hj => hn i j (Finset.mem_Ioi.mp hj)) ?_
  intro i _
  exact Finset.prod_le_prod (fun j hj => hn i j (Finset.mem_Ioi.mp hj))
    (fun j hj => hgap i j (Finset.mem_Ioi.mp hj))

end FrontierWitness.Jet
end
