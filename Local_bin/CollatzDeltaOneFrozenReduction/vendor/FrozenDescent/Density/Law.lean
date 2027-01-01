/- Adapted from Level.Descent.Density.Law by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import Level.FixedTime.Transfer
public import CollatzPosDens.Transfer.RefDensityMean

/-! The reference probability law on integer arguments. -/
@[expose] public section

namespace CollatzLocal.Descent
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime

noncomputable def rho (k x : ℕ) : ℝ := refDensity k x

theorem rho_nn (k x : ℕ) : 0 ≤ rho k x := refDensity_nonneg _ _

theorem rho_size (k x : ℕ) : rho k x ≤ 3 ^ k := by
  rw [← sum_refDensity]
  exact single_le_sum (f := refDensity k) (fun y _ => refDensity_nonneg _ _) (mem_univ (x : ResidueGroup k))

theorem rho_zero (x : ℕ) : rho 0 x = 1 := by
  have h : (univ : Finset (ResidueGroup 0)) = {(x : ResidueGroup 0)} := by
    ext y
    have he : y = (x : ResidueGroup 0) := by
      have : Subsingleton (ResidueGroup 0) := by
        unfold ResidueGroup; simp only [pow_zero]; infer_instance
      exact Subsingleton.elim _ _
    simp [he]
  have hs := sum_refDensity 0
  rw [h, sum_singleton] at hs
  exact hs.trans (pow_zero (3 : ℝ))

def back (x : ℕ) := (2 * x - 1) / 3

theorem back_step {x : ℕ} (hx : x % 3 = 2) :
    Odd (back x) ∧ tmap (back x) = x ∧ 3 * back x + 1 = 2 * x := by
  unfold tmap back
  rw [Nat.odd_iff]
  split <;> omega

theorem step_back {x : ℕ} (hx : Odd x) :
    tmap x % 3 = 2 ∧ back (tmap x) = x ∧ 3 * x + 1 = 2 * tmap x := by
  rw [Nat.odd_iff] at hx
  unfold back tmap
  split <;> omega

private theorem ref_fiber (k x : ℕ) (z : ResidueGroup k) :
    refStep k 1 z = (x : ResidueGroup (k + 1)) ↔ x % 3 = 2 ∧ (back x : ResidueGroup k) = z := by
  have he := refStep_one_eq_intCast_iff k (x : ℤ) z
  rw [Int.cast_natCast, Int.cast_natCast] at he
  rw [he]
  have ha (h : x % 3 = 2) :
      bsrc [true] (x : ℚ) = ↑(back x) := by
    have hb : (3 : ℚ) * back x + 1 = 2 * x := by exact_mod_cast (back_step h).2.2
    simp only [bsrc, bstep, List.foldl_cons, List.foldl_nil, ite_true]
    linarith
  constructor
  · rintro ⟨hv,hz⟩
    obtain ⟨m,hm⟩ := bvalid_iff_exists_int.mp hv
    simp only [bsrc, bstep, List.foldl_cons, List.foldl_nil, ite_true] at hm
    have hi : (2 : ℤ) * x - 1 = 3 * m := by
      exact_mod_cast (show (2 : ℚ) * x - 1 = 3 * m by linarith)
    have hr : x % 3 = 2 := by omega
    refine ⟨hr, ?_⟩
    simpa [ha hr] using hz
  · rintro ⟨h,hz⟩
    rw [ha h]
    exact ⟨by simp [BValid, ha h], by simpa using hz⟩

theorem rho_step (k x : ℕ) :
    rho (k + 1) x = rho (k + 1) (2 * x) / 2 +
      (if x % 3 = 2 then 3 / 2 * rho k (back x) else 0) := by
  have h := refDensity_succ_binary k (x : ResidueGroup (k + 1))
  unfold rho
  rw [h, Nat.cast_mul, Nat.cast_ofNat]
  by_cases hx : x % 3 = 2
  · have hs : univ.filter (fun z => refStep k 1 z = (x : ResidueGroup (k + 1))) =
        {(back x : ResidueGroup k)} := by
      ext y
      simp [ref_fiber, hx, eq_comm]
    rw [hs, sum_singleton, ite_eq_left hx]
    ring
  · rw [sum_eq_zero (fun y hy => absurd ((ref_fiber k x y).mp (mem_filter.mp hy).2).1 hx),
      ite_eq_right hx]
    ring

end CollatzLocal.Descent
end
