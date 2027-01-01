/- Adapted from Level.Descent.Density.Period by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Law
public import CollatzPosDens.Transfer.S02Reduction

/-! Full periods of the trit density and its projected differences. -/

@[expose] public section
namespace CollatzLocal.Descent
open Finset CollatzPosDens

theorem period_one (k : ℕ) (f : ResidueGroup k → ℝ) :
    ∑ x ∈ range (3 ^ k), f x = ∑ y, f y := by
  refine sum_bij' (fun x _ => (x : ResidueGroup k)) (fun y _ => y.val)
    (fun _ _ => mem_univ _) (fun y _ => mem_range.mpr (val_lt_three_pow y)) ?_ ?_
    (by intros; rfl)
  · intro x hx
    exact (ZMod.val_natCast (3 ^ k) x).trans (Nat.mod_eq_of_lt (mem_range.mp hx))
  · intro y _
    exact ZMod.natCast_zmod_val y

theorem period_range (k : ℕ) (f : ResidueGroup k → ℝ) {n : ℕ} (hd : 3 ^ k ∣ n) :
    ∑ x ∈ range n, f x = n * residueAvg k f := by
  obtain ⟨j,rfl⟩ := hd
  have eq (a b : ℕ) : f ((↑(3 ^ k * a + b : ℕ)) : ResidueGroup k) = f b := by
    simp [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, three_pow_self_residueGroup]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    simp_rw [eq]
    rw [period_one, Nat.cast_add, add_mul]
    congr 1
    rw [residueAvg_def, Nat.cast_pow, Nat.cast_ofNat, mul_inv_cancel_left₀ (by positivity)]

theorem period_span (k : ℕ) (f : ResidueGroup k → ℝ) {a b : ℕ}
    (hab : a ≤ b) (ha : 3 ^ k ∣ a) (hb : 3 ^ k ∣ b) :
    ∑ x ∈ Ico a b, f x = ((b : ℝ) - a) * residueAvg k f := by
  rw [sum_Ico_eq_sub _ hab, period_range k f ha, period_range k f hb, sub_mul]

theorem rho_sum (k : ℕ) {a b : ℕ} (hab : a ≤ b) (ha : 3 ^ k ∣ a) (hb : 3 ^ k ∣ b) :
    ∑ x ∈ Ico a b, rho k x = (b : ℝ) - a := by
  unfold rho
  rw [period_span _ _ hab ha hb, residueAvg_refDensity, mul_one]

noncomputable def dist {m n : ℕ} (h : m ≤ n) : ℝ :=
  residueAvg n (fun z => |refDensity n z - refDensity m (residueReduction h z)|)

theorem dist_sum {m n a b : ℕ} (h : m ≤ n) (hab : a ≤ b) (ha : 3 ^ n ∣ a) (hb : 3 ^ n ∣ b) :
    ∑ x ∈ Ico a b, |rho n x - rho m x| = ((b : ℝ) - a) * dist h := by
  unfold dist
  rw [← period_span _ _ hab ha hb]
  exact sum_congr rfl fun x _ => by rw [residueReduction_natCast]; rfl

end CollatzLocal.Descent
end
