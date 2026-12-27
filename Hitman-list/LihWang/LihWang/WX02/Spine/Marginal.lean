import LihWang.WX02.Spine.Boundary
import LihWang.WX02.Spine.Odds
import Mathlib.Topology.Algebra.Monoid

/-! A direct matrix consequence of the local gain. Each row makes an
independent choice. A column is counted if exactly one row chose it.
The different column events are not assumed independent. -/

noncomputable section
namespace LihWang.WX02
open Finset
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}

def columnOne (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : ℝ :=
  ∑ i, A i j * ∏ l ∈ univ.erase i, (1-A l j)

def columnV (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : ℝ :=
  ∑ i, (A i j - 1/(n : ℝ))^2

def columnLog (n : ℕ) : ℝ := ((n : ℝ)-1) * Real.log (1-1/(n : ℝ))

private theorem positive_lt_one (hn : 2 ≤ n) (hA : DS A) (hp : Positive A) (i j : Fin n) :
    A i j < 1 := by
  have he : (univ.erase i).Nonempty := by
    apply Finset.card_pos.mp
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    omega
  have h : 0 < ∑ l ∈ univ.erase i, A l j := sum_pos (fun l _ => hp l j) he
  have hcol := add_sum_erase univ (fun l => A l j) (mem_univ i)
  rw [hA.2.2 j] at hcol
  linarith only [h,hcol]

theorem column_one_positive (hn : 2 ≤ n) (hA : DS A) (hp : Positive A) (j : Fin n) :
    Real.exp (columnLog n + gainCoeff n * columnV A j) ≤ columnOne A j := by
  have hlt := fun i => positive_lt_one hn hA hp i j
  have he : (∏ i, (1-A i j)) * (∑ i, A i j/(1-A i j)) = columnOne A j := by
    rw [columnOne, mul_sum]
    refine sum_congr rfl ?_
    intro i hi
    have hu := (sub_pos.mpr (hlt i)).ne'
    rw [← mul_prod_erase univ (fun l => 1-A l j) hi]
    field_simp <;> ring
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hpos : 0 < columnOne A j := by
    unfold columnOne
    refine sum_pos ?_ univ_nonempty
    intro i _
    exact mul_pos (hp i j) (prod_pos (fun l _ => sub_pos.mpr (hlt l)))
  have hb := stage_gain_of_odds hn (by simp : (univ : Finset (Fin n)).card = n)
    (x := fun i => A i j) (hA.2.2 j) (fun i _ => hp i j) (fun i _ => hlt i)
  rw [he] at hb
  refine (Real.exp_le_exp.mpr ?_).trans (Real.exp_log hpos).le
  unfold columnLog columnV
  linarith only [hb]

/-- Endpoints with zero entries, including columns containing a one,
are handled before taking any logarithm of the marginal probability. -/
theorem column_one_bound (hn : 2 ≤ n) (hA : DS A) (j : Fin n) :
    Real.exp (columnLog n + gainCoeff n * columnV A j) ≤ columnOne A j := by
  have hb (i : Fin n) : Continuous (fun s : ℝ => blend A s i j) := by
    simp only [blend, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  have hc : Continuous (fun s : ℝ => columnV (blend A s) j) := by
    exact continuous_finsetSum
      (f := fun i s => (blend A s i j - 1/(n : ℝ))^2)
      univ (fun i _ => ((hb i).sub continuous_const).pow 2)
  have hd : Continuous (fun s : ℝ => columnOne (blend A s) j) := by
    exact continuous_finsetSum
      (f := fun i s => blend A s i j * ∏ l ∈ univ.erase i, (1-blend A s l j))
      univ (fun i _ => (hb i).mul (continuous_finsetProd
        (f := fun l s => 1-blend A s l j) (univ.erase i)
        (fun l _ => continuous_const.sub (hb l))))
  let C := {s : ℝ | Real.exp (columnLog n + gainCoeff n * columnV (blend A s) j)
    ≤ columnOne (blend A s) j}
  have hclosed : IsClosed C :=
    isClosed_le (Real.continuous_exp.comp (continuous_const.add (continuous_const.mul hc))) hd
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ C := by
    intro s hs
    exact column_one_positive hn (blend_ds (by omega) hA hs.1.le hs.2)
      (blend_positive (by omega) hA hs.1.le hs.2) j
  have ht : (1 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨zero_le_one,le_rfl⟩
  have hfinal : (1 : ℝ) ∈ C := closure_minimal hsub hclosed ht
  have he : blend A 1 = A := by simp [blend]
  change Real.exp (columnLog n + gainCoeff n * columnV (blend A 1) j)
    ≤ columnOne (blend A 1) j at hfinal
  rwa [he] at hfinal


/-- Sum of log marginal probabilities. This makes no assertion about
the dependence of the n one-hit events. -/
theorem column_log_gain (hn : 2 ≤ n) (hA : DS A) :
    (n : ℝ) * columnLog n + gainCoeff n * variance A ≤
    ∑ j, Real.log (columnOne A j) := by
  have he (j : Fin n) : columnLog n + gainCoeff n * columnV A j ≤
      Real.log (columnOne A j) := by
    have h := Real.log_le_log (Real.exp_pos _) (column_one_bound hn hA j)
    rwa [Real.log_exp] at h
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => he j)
  have hv : (∑ j, columnV A j) = variance A := by
    unfold columnV variance
    exact Finset.sum_comm
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin,
    ← mul_sum, hv] at hs
  exact hs

end LihWang.WX02
end
