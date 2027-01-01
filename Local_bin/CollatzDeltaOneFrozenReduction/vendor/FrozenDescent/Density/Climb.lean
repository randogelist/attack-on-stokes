/- Adapted from Level.Descent.Density.Climb by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Slab
public import FrozenDescent.Density.Smooth
public import FrozenDescent.Density.Net

/-! The sum of the transfer errors is bounded by the drop in a potential. -/

@[expose] public section
namespace CollatzLocal.Descent
open Finset
variable {F : ℕ → Prop} {m t : ℕ}

def stretch (t : ℕ) : ℕ := 3 ^ t * firstScale

theorem stretch_succ (t : ℕ) : stretch (t + 1) = 3 * stretch t := by
  rw [stretch, stretch, pow_succ', mul_assoc]

theorem stretch_big (t : ℕ) : 2 ^ 640 ≤ stretch t := by
  have h : 2 ^ 640 ≤ (3 : ℕ) ^ 116999 :=
    (Nat.pow_le_pow_left (by decide : 2 ≤ 3) 640).trans
      (Nat.pow_le_pow_right (by decide) (by decide))
  unfold stretch firstScale
  exact (h.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 1024))).trans
    (Nat.le_mul_of_pos_left _ (by positivity))

theorem stretch_pos (t : ℕ) : 0 < stretch t := lt_of_lt_of_le (by positivity) (stretch_big t)

theorem stretch_dvd (hm : m ≤ 116999) (t : ℕ) : 3 ^ (m + t) ∣ stretch t := by
  rw [Nat.add_comm, pow_add]
  exact Nat.mul_dvd_mul_left _ (dvd_mul_of_dvd_right (pow_dvd_pow 3 hm) _)

noncomputable def reserve (m t : ℕ) : ℝ :=
  47000 / ((m : ℝ) + t + 4999) + 10000 / (stretch t : ℝ)

noncomputable def ledger (F : ℕ → Prop) (m t : ℕ) : ℝ :=
  slab F (stretch t) (m + t)

private theorem drop_price (x : ℝ) (hx : 0 < x) :
    47000 / (x+1)^2 + 47000 / (x+1) ≤ 47000 / x := by
  field_simp
  nlinarith

theorem ledger_step (hf : Stable F) (lo : 87000 ≤ m) (hi : m ≤ 112000) (t : ℕ) :
    |ledger F m (t + 1) - ledger F m t| + reserve m (t + 1) ≤ reserve m t := by
  have hd : 3 ^ (m + t + 4999) ∣ stretch t := by
    rw [show m + t + 4999 = m + 4999 + t by omega]
    exact stretch_dvd (by omega) _
  have h := slab_move hf (stretch_big t) hd
  have g := distance_bound (by omega : 92000 ≤ m + t + 5000)
    (Nat.le_add_right (m+t) 5000) le_rfl
  have hx := drop_price ((m : ℝ) + t + 4999) (by positivity)
  have hpos : (0 : ℝ) < stretch t := by exact_mod_cast stretch_pos t
  have hh : 5000 / (stretch t : ℝ) + 10000 / (3 * (stretch t : ℝ)) ≤
      10000 / (stretch t : ℝ) := by field_simp; norm_num
  unfold ledger reserve
  rw [stretch_succ, ← Nat.add_assoc]
  push_cast at g ⊢
  rw [show (m : ℝ) + (t + 1) + 4999 = m + t + 5000 by ring]
  rw [show (m : ℝ) + t + 4999 + 1 = m + t + 5000 by ring] at hx
  simp only [div_eq_mul_inv] at h g hx hh ⊢
  linarith only [h,g,hx,hh]

theorem ledger_diff (hf : Stable F) (lo : 87000 ≤ m) (hi : m ≤ 112000)
    {i j : ℕ} (h : i ≤ j) :
    |ledger F m j - ledger F m i| + reserve m j ≤ reserve m i := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    linarith only [abs_sub_le (ledger F m (j + 1)) (ledger F m j) (ledger F m i),
      ledger_step hf lo hi j, ih]

theorem reserve_start (lo : 87000 ≤ m) : reserve m 0 ≤ 0.52 := by
  have hb : (2000000 : ℝ) ≤ stretch 0 := by
    have hl : 2000000 ≤ stretch 0 := (show 2000000 ≤ (2:ℕ) ^ 21 by decide).trans
      ((Nat.pow_le_pow_right (by decide) (by decide : 21 ≤ 640)).trans (stretch_big 0))
    exact_mod_cast hl
  have hm : (87000 : ℝ) ≤ m := by exact_mod_cast lo
  unfold reserve
  exact le_trans (add_le_add
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num : (0:ℝ) < 91999) (by linarith))
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hb)) (by norm_num)

end CollatzLocal.Descent
end
