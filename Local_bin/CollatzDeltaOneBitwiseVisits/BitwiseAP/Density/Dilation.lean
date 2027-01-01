-- Adapted from Rahil Banthia, copyright 2026, Apache-2.0.
-- Lean 4.33 extraction with local namespaces. See THIRD_PARTY/BitwiseAP.txt.
module

public import BitwiseAP.Density.Bias

/-! Counting a fixed residue class using a periodic weight. -/

@[expose] public section
namespace BitwiseAP.Descent
open Finset
variable {F : ℕ → Prop} {p r : ℕ}

noncomputable def lane (p r n : ℕ) : ℝ := if n % p = r then p else 0

theorem lane_mean (hr : r < p) : PeriodMean (lane p r) p 1 where
  pos := by omega
  shift := by intro x; simp [lane, Nat.add_mod]
  total := by
    rw [sum_eq_single_of_mem r (mem_range.mpr hr)]
    · simp [lane,Nat.mod_eq_of_lt hr]
    · intro i hi h
      simp [lane,Nat.mod_eq_of_lt (mem_range.mp hi), h]

noncomputable def progression (F : ℕ → Prop) (p r n : ℕ) :=
  ∑ i ∈ range n, lamp F (p*i+r)

theorem measured_lane (F : ℕ → Prop) (hr : r < p) (n : ℕ) :
    measured F (lane p r) (p*n) = p * progression F p r n := by
  induction n with
  | zero => simp [measured,progression]
  | succ n ih =>
    unfold measured progression at ih ⊢
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ, mul_add,
      sum_eq_single_of_mem r (mem_range.mpr hr)]
    · simp [lane,Nat.mul_add_mod,Nat.mod_eq_of_lt hr,mul_comm]
    · intro j hj h
      simp [lane,Nat.mul_add_mod,Nat.mod_eq_of_lt (mem_range.mp hj), h]

theorem progression_error (hf : Stable F) (hr : r < p) :
    Sublinear fun n => (p:ℝ) * progression F p r n - tally F (p*n) := by
  apply ((periodic_error hf (lane_mean hr)).reindex p).congr
  intro n
  rw [measured_lane F hr,one_mul]

end BitwiseAP.Descent
end
