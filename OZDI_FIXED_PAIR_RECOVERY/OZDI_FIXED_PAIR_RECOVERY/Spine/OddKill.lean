import OZDI_FIXED_PAIR_RECOVERY.Spine.Kill
import OZDI_FIXED_PAIR_RECOVERY.Spine.Small

/-!
# Elimination on odd samples

The reflected positive branch vanishes at the large odd samples. A nonzero
polynomial perturbation would force the opposite branch to agree eventually
with a polynomial. Its limit fixes that polynomial, and the term at two
rules out the resulting identity.
-/

open Filter Polynomial
open scoped Topology

namespace OZDI.FixedPair

theorem kill_U (k : ℕ) (U P : Polynomial ℂ) (hP : P ≠ 0)
    (h : ∀ᶠ m : ℕ in atTop,
      P.eval (2 * (m : ℂ) + 1) * U.eval (2 * (m : ℂ) + 1) *
        (riemannZeta (2 * (k : ℂ) + 1 + (2 * (m : ℂ) + 1)) +
          U.eval (-(2 * (m : ℂ) + 1))) = 0) : U = 0 := by
  by_contra hu
  have hz : Tendsto (fun m : ℕ => ‖2 * (m : ℂ) + 1‖) atTop atTop := by
    have hnat : Tendsto (fun i : ℕ => ‖(i : ℂ)‖) atTop atTop := by
      simp only [Complex.norm_natCast]
      exact tendsto_natCast_atTop_atTop
    have hs : Tendsto (fun m : ℕ => 2 * m + 1) atTop atTop := by
      refine tendsto_atTop.2 fun n => ?_
      filter_upwards [eventually_ge_atTop n] with m hm
      omega
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one] using hnat.comp hs
  obtain ⟨δ, hδ, hfloor⟩ :=
    nonzero_eval_floor (P * U) (mul_ne_zero hP hu)
      (z := fun m : ℕ => 2 * (m : ℂ) + 1) hz
  have heq : ∀ᶠ m : ℕ in atTop,
      riemannZeta (2 * (k : ℂ) + 1 + (2 * (m : ℂ) + 1)) +
        U.eval (-(2 * (m : ℂ) + 1)) = 0 := by
    filter_upwards [hfloor, h] with m hm he
    rw [eval_mul] at hm
    exact (mul_eq_zero.mp he).resolve_left (norm_pos_iff.mp (hδ.trans_le hm))
  have hlim : Tendsto (fun m : ℕ =>
      riemannZeta (2 * (k : ℂ) + 1 + (2 * (m : ℂ) + 1))) atTop (𝓝 1) := by
    have hs : Tendsto (fun m : ℕ => 2 * k + 1 + (2 * m + 1)) atTop atTop := by
      refine tendsto_atTop.2 fun n => ?_
      filter_upwards [eventually_ge_atTop n] with m hm
      omega
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one] using tendsto_zeta_nat.comp hs
  have hone : 1 + U = 0 := by
    by_contra hn
    have hneg : Tendsto (fun m : ℕ => ‖-(2 * (m : ℂ) + 1)‖) atTop atTop := by
      simpa only [norm_neg] using hz
    obtain ⟨ε, hε, hlow⟩ :=
      nonzero_eval_floor (1 + U) hn (z := fun m : ℕ => -(2 * (m : ℂ) + 1)) hneg
    have ht : Tendsto (fun m : ℕ => (1 + U).eval (-(2 * (m : ℂ) + 1)))
        atTop (𝓝 0) := by
      have hd := (show Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1)
        from tendsto_const_nhds).sub hlim
      rw [sub_self] at hd
      refine hd.congr' ?_
      filter_upwards [heq] with m hm
      rw [eval_add, eval_one]
      linear_combination -hm
    have hsmall : ∀ᶠ m : ℕ in atTop, ‖(1 + U).eval (-(2 * (m : ℂ) + 1))‖ < ε :=
      ht.norm.eventually (gt_mem_nhds (by simpa only [norm_zero] using hε))
    obtain ⟨m, hm, hl⟩ := (hlow.and hsmall).exists
    exact (not_lt_of_ge hm) hl
  have hc : U = -1 := eq_neg_of_add_eq_zero_right hone
  obtain ⟨m, hm⟩ := heq.exists
  rw [hc, eval_neg, eval_one, ← sub_eq_add_neg] at hm
  have htwo := zeta_nat_two_lower (show 1 < 2 * k + 1 + (2 * m + 1) by omega)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at htwo
  rw [hm, norm_zero] at htwo
  exact (not_lt_of_ge htwo) (by positivity)

end OZDI.FixedPair
