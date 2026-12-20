import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06ZetaUnit
import Mathlib.NumberTheory.LSeries.Linearity

/-!
# WX-06. Discrete polar terms

A repeated entry represents its multiplicity. For one pole β the model
sequence starts at 2, so the entire remainder is ζ₀(s+1-β) - 1.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

structure PoleList where
  size : ℕ
  loc : Fin size → ℂ
  bound : ∀ i, (loc i).re ≤ 1

namespace PoleList

def powerRow (β : ℂ) (n : ℕ) : ℂ := (n : ℂ) ^ (β-1)
def poleRow (β : ℂ) : ℕ → ℂ := powerRow β - LSeries.delta

theorem powerRow_term (β s : ℂ) :
    LSeries.term (powerRow β) s = LSeries.term (fun _ => 1) (s+1-β) := by
  funext n
  by_cases hn : n = 0
  · simp [hn]
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, powerRow,
    ← Complex.cpow_sub _ _ hn', one_div, ← Complex.cpow_neg]
  congr 1
  ring

private theorem delta_summable (s : ℂ) : LSeriesSummable LSeries.delta s := by
  have h : HasSum (LSeries.term LSeries.delta s)
      (∑ n ∈ ({1} : Finset ℕ), LSeries.term LSeries.delta s n) := by
    refine hasSum_sum_of_ne_finset_zero ?_
    intro n hn
    simp only [Finset.mem_singleton] at hn
    rw [LSeries.term_delta, if_neg hn]
  exact h.summable

theorem poleRow_series {β s : ℂ} (hb : β.re ≤ 1) (hs : 2 < s.re) :
    LSeriesSummable (poleRow β) s ∧
    LSeries (poleRow β) s = 1/(s-β) + (zetaUnit (s+1-β) - 1) := by
  have h : 1 < (s+1-β).re := by
    rw [Complex.sub_re, Complex.add_re, Complex.one_re]
    linarith
  have hp : LSeriesSummable (powerRow β) s := by
    rw [LSeriesSummable, powerRow_term]
    exact zetaUnit_summable h
  have hl : LSeries (powerRow β) s = LSeries (fun _ => 1) (s+1-β) := by
    unfold LSeries
    rw [powerRow_term]
  refine ⟨hp.sub (delta_summable s), ?_⟩
  rw [poleRow, LSeries_sub hp (delta_summable s), hl, LSeries_delta, Pi.one_apply,
    zetaUnit_lseries h, show s+1-β-1 = s-β by ring]
  ring

variable (B : PoleList)

def row : ℕ → ℂ := ∑ i, poleRow (B.loc i)

def mainTerm (X : ℕ) : ℂ := ∑ m ∈ Finset.range X, B.row (m+1)

def polar (s : ℂ) : ℂ := ∑ i, 1/(s-B.loc i)

def regular : ℂ → ℂ := ∑ i, fun s : ℂ => zetaUnit (s+1-B.loc i) - 1

theorem main_zero : B.mainTerm 0 = 0 := by simp [mainTerm]

theorem main_one : B.mainTerm 1 = 0 := by
  simp [mainTerm, row, Finset.sum_apply, poleRow, powerRow, LSeries.delta]

theorem main_step (n : ℕ) : B.mainTerm (n+1) - B.mainTerm n = B.row (n+1) := by
  unfold mainTerm
  rw [Finset.sum_range_succ, add_sub_cancel_left]

theorem regular_analytic : AnalyticOnNhd ℂ B.regular Set.univ := by
  unfold regular
  apply Finset.analyticOnNhd_sum
  intro i _ z _
  have h : AnalyticAt ℂ (fun s : ℂ => s + 1 - B.loc i) z :=
    (analyticAt_id.add (analyticAt_const (v := (1:ℂ)))).sub (analyticAt_const (v := B.loc i))
  exact ((zetaUnit_analytic _ (Set.mem_univ _)).comp h).sub (analyticAt_const (v := (1:ℂ)))

theorem row_series {s : ℂ} (hs : 2 < s.re) :
    LSeriesSummable B.row s ∧ LSeries B.row s = B.polar s + B.regular s := by
  have ht : ∀ i ∈ (Finset.univ : Finset (Fin B.size)),
      LSeriesSummable (poleRow (B.loc i)) s :=
    fun i _ => (poleRow_series (B.bound i) hs).1
  refine ⟨LSeriesSummable.sum (f := fun i => poleRow (B.loc i)) ht, ?_⟩
  rw [row, LSeries_sum (f := fun i => poleRow (B.loc i)) ht, polar, regular,
    Finset.sum_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (poleRow_series (B.bound i) hs).2

end PoleList

end Secondgen.Admission.OddURH.WX06

end
