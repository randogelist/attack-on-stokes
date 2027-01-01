/- Adapted from Level.Descent.Density.Flux by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Window

/-! A balance law on three adjacent multiplicative intervals. -/

@[expose] public section
namespace CollatzLocal.Descent

open Finset CollatzPosDens.Level.FixedTime
open scoped Classical

variable {F : ℕ → Prop} {a b c : ℕ}

theorem parts (F : ℕ → Prop) (k a b : ℕ) :
    full F k a b = partO F k a b + partE F k a b :=
  (sum_filter_add_sum_filter_not _ Odd _).symm

theorem partE_add (F : ℕ → Prop) (k : ℕ) (ha : a ≤ b) (hb : b ≤ c) :
    partE F k a b + partE F k b c = partE F k a c := by
  simp only [partE, sum_filter]
  exact sum_Ico_consecutive _ ha hb

theorem partO_add (F : ℕ → Prop) (k : ℕ) (ha : a ≤ b) (hb : b ≤ c) :
    partO F k a b + partO F k b c = partO F k a c := by
  simp only [partO, sum_filter]
  exact sum_Ico_consecutive _ ha hb

theorem full_add (F : ℕ → Prop) (k : ℕ) (ha : a ≤ b) (hb : b ≤ c) :
    full F k a b + full F k b c = full F k a c :=
  sum_Ico_consecutive _ ha hb

noncomputable def defect (F : ℕ → Prop) (k a : ℕ) : ℝ :=
  ∑ y ∈ (Ico (2 * a) (6 * a)).filter Odd, ticket F k y / (3 * (y : ℝ) + 1)

private theorem half_pull (hf : Stable F) (k : ℕ) {x : ℕ}
    (hx : 2 ^ 640 ≤ x) (he : ¬Odd x) :
    rho k x * (1 / 2 * (if F (tmap x) then 1 / (tmap x : ℝ) else 0)) = ticket F k x := by
  simp only [ticket,hf _ hx]
  have hs : (x : ℝ) = 2 * (tmap x : ℝ) := by
    have h : x = 2 * tmap x := by rw [Nat.odd_iff] at he; unfold tmap; split <;> omega
    exact_mod_cast h
  split
  · conv => rhs; rhs; rw [hs]
    ring
  · ring

private theorem triple_pull (hf : Stable F) (k : ℕ) {x : ℕ}
    (hx : 2 ^ 640 ≤ x) (ho : Odd x) :
    rho k x * (3 / 2 * (if F (tmap x) then 1 / (tmap x : ℝ) else 0)) =
      ticket F k x - ticket F k x / (3 * (x : ℝ) + 1) := by
  simp only [ticket,hf _ hx]
  have he : 3 * (x : ℝ) + 1 = 2 * tmap x := by exact_mod_cast (step_back ho).2.2
  have hp : (0 : ℝ) < x := Nat.cast_pos.mpr ho.pos
  have hh : (0 : ℝ) < tmap x := by linarith only [hp, he]
  split
  · rw [he]
    field_simp
    <;> nlinarith only [congrArg (fun v : ℝ => v * rho k x) he]
  · ring

theorem transport (hf : Stable F) (ha : 2 ^ 640 ≤ a) (k : ℕ) :
    full F (k + 1) (3 * a) (9 * a) =
      partE F (k + 1) (6 * a) (18 * a) + partO F k (2 * a) (6 * a) - defect F k a := by
  have hy : ∀ y, Odd y → (3 * a ≤ tmap y ∧ tmap y < 9 * a ↔ 2 * a ≤ y ∧ y < 6 * a) := by
    intro y h
    have := (step_back h).2.2
    omega
  have hu := step_interval k _ _ _ _ (fun y => if F y then 1 / (y : ℝ) else 0) hy
  rw [show 2 * (3 * a) = 6 * a by omega, show 2 * (9 * a) = 18 * a by omega] at hu
  refine Eq.trans (sum_congr rfl fun y _ => ?_) (hu.trans ?_)
  · unfold ticket
    split <;> ring
  · rw [partE, partO, defect, add_sub_assoc, ← sum_sub_distrib]
    refine congrArg₂ (· + ·) (sum_congr rfl ?_) (sum_congr rfl ?_)
    · intro y h
      exact half_pull hf _ (ha.trans (le_trans (by omega) (mem_Ico.mp (mem_filter.mp h).1).1))
        (mem_filter.mp h).2
    · intro y h
      exact triple_pull hf _ (ha.trans (le_trans (by omega) (mem_Ico.mp (mem_filter.mp h).1).1))
        (mem_filter.mp h).2

theorem balance (hf : Stable F) (ha : 2 ^ 640 ≤ a) (k : ℕ) :
    net F (3 * a) (k + 1) - net F a k =
      full F (k + 1) (3 * a) (6 * a) - full F k (3 * a) (6 * a) + defect F k a := by
  have h := transport hf ha k
  rw [← full_add F _ (by omega : 3 * a ≤ 6 * a) (by omega : 6 * a ≤ 9 * a),
    parts F (k + 1) (6 * a), ← partE_add F _ (by omega : 6 * a ≤ 9 * a) (by omega : 9 * a ≤ 18 * a),
    ← partO_add F _ (by omega : 2 * a ≤ 3 * a) (by omega)] at h
  rw [net, net, parts F k, show 3 * (3 * a) = 9 * a by omega,
    show 6 * (3 * a) = 18 * a by omega, show 2 * (3 * a) = 6 * a by omega]
  linarith only [h]

end CollatzLocal.Descent
end
