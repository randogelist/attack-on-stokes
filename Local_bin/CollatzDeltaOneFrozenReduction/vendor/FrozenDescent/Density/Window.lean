/- Adapted from Level.Descent.Density.Window by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Split

/-! The signed expression evaluated at the lower end of the ternary comparison. -/

@[expose] public section
namespace CollatzLocal.Descent
open Finset CollatzPosDens.Level.FixedTime CollatzLocal.Rival CollatzLocal.Slide
open scoped Classical

noncomputable def ticket (F : ℕ → Prop) (k y : ℕ) : ℝ :=
  if F y then rho k y / y else 0

noncomputable def full (F : ℕ → Prop) (k a b : ℕ) : ℝ :=
  ∑ x ∈ Ico a b, ticket F k x
noncomputable def partO (F : ℕ → Prop) (k a b : ℕ) : ℝ :=
  ∑ x ∈ (Ico a b).filter Odd, ticket F k x
noncomputable def partE (F : ℕ → Prop) (k a b : ℕ) : ℝ :=
  ∑ x ∈ (Ico a b).filter (fun x => ¬Odd x), ticket F k x
noncomputable def net (F : ℕ → Prop) (a k : ℕ) : ℝ :=
  partE F k (3 * a) (6 * a) - partO F k (2 * a) (3 * a)

def firstScale := 1024 * (3 : ℕ) ^ 116999

theorem scale_eq : scale = 3 * firstScale := by
  unfold scale firstScale
  rw [show (117000 : ℕ) = 116999 + 1 from rfl, pow_succ', mul_left_comm]

private theorem unit_flux (F : ℕ → Prop) {a : ℕ} (ha : scale = 3 * a) (x k : ℕ)
    (hx : x < 6 * a) (hk : active k) :
    cell F 0 k x =
      (if 3 * a ≤ x ∧ ¬Odd x then ticket F k x else 0) -
      (if 2 * a ≤ x ∧ x < 3 * a ∧ Odd x then ticket F k x else 0) := by
  have hg : gain x 0 = 1 := by simp [gain, oddCount]
  simp only [cell, flow, hg, charge, mark, show advance x 0 = x from rfl, oddCount,
    Nat.add_zero, hk, true_and, one_mul, ticket, ha, Nat.odd_iff]
  have hh : tmap x = if x % 2 = 0 then x / 2 else (3 * x + 1) / 2 := by
    unfold tmap
    split_ifs <;> omega
  by_cases he : F x
  · simp only [he, ite_true, hh]
    split_ifs <;> first | omega | ring
  · simp [he]

theorem cell_net (F : ℕ → Prop) (k : ℕ) :
    ∑ x ∈ range (span 0), cell F 0 k x =
      if active k then net F firstScale k else 0 := by
  by_cases hk : active k
  · let a := firstScale
    have he : span 0 = 6 * a := by
      rw [span, scale_eq, pow_zero, one_mul, ← mul_assoc]; rfl
    rw [he, ite_eq_left hk]
    have e : (range (6 * a)).filter (fun x => 3 * a ≤ x ∧ ¬Odd x) =
        (Ico (3 * a) (6 * a)).filter (fun x => ¬Odd x) := by
      ext x
      simp only [mem_filter, mem_Ico, mem_range, Nat.odd_iff]
      omega
    have o : (range (6 * a)).filter (fun x => 2 * a ≤ x ∧ x < 3 * a ∧ Odd x) =
        (Ico (2 * a) (3 * a)).filter Odd := by
      ext x
      simp only [mem_filter, mem_Ico, mem_range, Nat.odd_iff]
      omega
    refine Eq.trans (sum_congr rfl fun x hx => unit_flux F scale_eq x k (mem_range.mp hx) hk) ?_
    rw [sum_sub_distrib, ← sum_filter, ← sum_filter, e, o]
    rfl
  · rw [ite_eq_right hk]
    apply sum_eq_zero
    intro x _
    simp [cell, flow, charge, oddCount, hk]

theorem initial (F : ℕ → Prop) :
    remaining F 0 = ∑ k ∈ Ico 87000 117000, net F firstScale k := by
  unfold remaining
  have h : ∀ i : ℕ, (∑ x ∈ range (span 0), cell F 0 i x) =
      if active i then net F firstScale i else 0 := cell_net F
  simp_rw [h]
  rw [show (117000 : ℕ) = 116999 + 1 by decide]
  have e : (range 117000).filter active = Ico 87000 117000 := by
    ext i
    simp only [mem_filter, mem_range, active, mem_Ico]
    omega
  have hs := sum_filter (s := range 117000) active (net F firstScale)
  rw [e, show (117000 : ℕ) = 116999 + 1 by decide, sum_range_succ'] at hs
  simpa only [show ¬active 0 by unfold active; omega, ite_false, add_zero] using hs.symm

end CollatzLocal.Descent
end
