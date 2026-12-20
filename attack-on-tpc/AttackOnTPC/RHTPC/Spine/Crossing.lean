import AttackOnTPC.RHTPC.Spine.Predictor

/-!
# Exact rank at sufficiently large crossings

Two consecutive doublings contribute at least one unit to h(m) when m ≥ 4.
The last increment of C at such a crossing is therefore at most one.
-/

set_option autoImplicit false

namespace AttackOnTPC.RHTPC
open Filter

private theorem crossing_H_double {n : ℕ} (hn : 1 ≤ n) : H n + 1 / 2 ≤ H (2*n) := by
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have he : Finset.Icc 1 (2*n) = Finset.Icc 1 n ∪ Finset.Ioc n (2*n) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hd : Disjoint (Finset.Icc 1 n) (Finset.Ioc n (2*n)) := by
    refine Finset.disjoint_left.mpr fun i hi hj => ?_
    exact ((Finset.mem_Ioc.mp hj).1).not_ge (Finset.mem_Icc.mp hi).2
  unfold H
  rw [he, Finset.sum_union hd]
  refine add_le_add le_rfl ?_
  calc
    (1 : ℝ) / 2 = ∑ _i ∈ Finset.Ioc n (2*n), ((2*n : ℕ) : ℝ)⁻¹ := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc, show 2*n-n = n by omega,
        Nat.cast_mul, Nat.cast_two, ← div_eq_mul_inv]
      exact (div_eq_div_iff (by norm_num) (by positivity)).mpr (by ring)
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨hni, hi2⟩ := Finset.mem_Ioc.mp hi
      exact inv_anti₀ (hp.trans (Nat.cast_lt.mpr hni)) (Nat.cast_le.mpr hi2)

private theorem crossing_h_ge {m : ℕ} (hm : 4 ≤ m) : 1 ≤ h m := by
  have hsq : 2*(2*m) ≤ m^2 := by
    rw [← mul_assoc, sq]
    exact Nat.mul_le_mul_right m hm
  have hH : H (2*(2*m)) ≤ H (m^2) := by
    unfold H
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro i hi
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hi
    exact Finset.mem_Icc.mpr ⟨hl, hu.trans hsq⟩
  have h1 := crossing_H_double (show 1 ≤ m by omega)
  have h2 := crossing_H_double (show 1 ≤ 2*m by omega)
  unfold h
  linarith only [h1, h2, hH]

private theorem crossing_step {m : ℕ} (hm : 4 ≤ m) : C m ≤ C (m-1) + 1 := by
  have he : Finset.Icc 2 m = insert m (Finset.Icc 2 (m-1)) := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hout : m ∉ Finset.Icc 2 (m-1) := by
    intro hi
    have := (Finset.mem_Icc.mp hi).2
    omega
  have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1) (crossing_h_ge hm)
  rw [inv_one] at hinv
  unfold C
  rw [he, Finset.sum_insert hout, add_comm]
  exact add_le_add le_rfl hinv

theorem a_tendsto : Tendsto a atTop atTop := by
  refine tendsto_atTop.2 fun N => ?_
  obtain ⟨K, hK⟩ := exists_nat_gt (C N)
  filter_upwards [eventually_ge_atTop K] with k hk
  by_contra! hlt
  have hu : (k : ℝ) ≤ C N := (a_spec k).2.trans (C_mono hlt.le)
  exact (hK.trans_le (Nat.cast_le.mpr hk)).not_ge hu

theorem floor_C_a : ∀ᶠ k : ℕ in atTop, ⌊C (a k)⌋₊ = k := by
  filter_upwards [a_tendsto.eventually (eventually_ge_atTop 4)] with k hk
  have hprev : C (a k - 1) < (k : ℝ) := by
    by_contra! hle
    have hmin := a_min (show 2 ≤ a k - 1 by omega) hle
    omega
  have hu : C (a k) < (k : ℝ) + 1 := by
    linarith only [hprev, crossing_step hk]
  have hl := (a_spec k).2
  refine le_antisymm ?_ (Nat.le_floor hl)
  by_contra! hgt
  have hs : k + 1 ≤ ⌊C (a k)⌋₊ := hgt
  have hcast : (k : ℝ) + 1 ≤ (⌊C (a k)⌋₊ : ℝ) := by exact_mod_cast hs
  exact hu.not_ge (hcast.trans (Nat.floor_le ((Nat.cast_nonneg k).trans hl)))

end AttackOnTPC.RHTPC
