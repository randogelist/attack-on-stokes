import AHVRPrimeZeroBounds
import Development.AbelianVarietyTheory.Proofs.GlobalInterpolation.FinsumMemLeOfSubset

/-! Cover each dyadic height band by unit windows around integer ordinates. -/

noncomputable section

namespace AHVR.PrimeReconstruction

theorem characterDyadicZeroCount_of_unitWindows {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) : CharacterDyadicZeroCount χ := by
  classical
  obtain ⟨C, hC, hwin⟩ := GlobalTheory.ZeroWindow.count_zeros_window
  let ord (z : ℂ) : ℝ := analyticOrderNatAt χ.LFunction z
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hlogq := Real.log_nonneg hq
  have hlog2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have hbox (m : ℕ) (Z : Finset ℂ) (hzeros : ∀ z ∈ Z, CayleyGRHClosure.DirichletNontrivialZero χ z)
      (hm : ∀ z ∈ Z, |z.im| ≤ m) :
      ∑ z ∈ Z, ord z ≤ (2 * m + 1) * (C * Real.log (q * ((m : ℝ) + 2))) := by
    let I := Finset.Icc (-(m : ℤ)) m
    have hmap (z) (hz : z ∈ Z) : ⌊z.im⌋ ∈ I := by
      obtain ⟨ha, hb⟩ := abs_le.mp (hm z hz)
      exact Finset.mem_Icc.mpr ⟨Int.le_floor.mpr (by exact_mod_cast ha),
        by simpa using Int.floor_mono hb⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmap ord]
    have hcard : (I.card : ℝ) = 2 * m + 1 := by
      have h := Int.card_Icc_of_le (a := -(m : ℤ)) (b := m) (by omega)
      dsimp [I]
      exact_mod_cast (show ((Finset.Icc (-(m : ℤ)) m).card : ℤ) = 2 * m + 1 by omega)
    rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro k hk
    obtain ⟨hfin, hkcount⟩ := hwin q χ hp k
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hkcount
    have hsub : Z.filter (fun z => ⌊z.im⌋ = k) ⊆ hfin.toFinset := by
      intro z hz
      have hzZ := (Finset.mem_filter.mp hz).1
      obtain rfl : ⌊z.im⌋ = k := (Finset.mem_filter.mp hz).2
      obtain ⟨hval, hlo, hhi⟩ := hzeros z hzZ
      apply hfin.mem_toFinset.mpr
      refine ⟨hlo, hhi, abs_le.mpr ⟨?_, ?_⟩, hval⟩ <;>
        linarith [Int.floor_le z.im, Int.lt_floor_add_one z.im]
    have hkabs : |(k : ℝ)| ≤ m := abs_le.mpr ⟨by exact_mod_cast (Finset.mem_Icc.mp hk).1,
      by exact_mod_cast (Finset.mem_Icc.mp hk).2⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)).trans
      (hkcount.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by gcongr)) hC.le))
  let D := Real.log q + 2 * Real.log 2
  have hD : 0 ≤ D := by dsimp [D]; linarith
  refine ⟨5 * C * D, C * Real.log (q * 2), by positivity,
    mul_nonneg hC.le (Real.log_nonneg (by linarith)), ?_⟩
  intro T Z hZ
  constructor
  · obtain ⟨hfin, hcount⟩ := hwin q χ hp 0
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hcount
    have hsub : Z.filter (fun z => |z.im| ≤ 1) ⊆ hfin.toFinset := by
      intro z hz
      obtain ⟨hz, ht⟩ := Finset.mem_filter.mp hz
      obtain ⟨hval, hlo, hhi⟩ := ((hZ z).mp hz).1
      exact hfin.mem_toFinset.mpr ⟨hlo, hhi, by simpa using ht, hval⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)).trans
      (by simpa using hcount)
  · intro j
    let m : ℕ := 2 ^ (j+1)
    have hbound := hbox m (Z.filter (fun z => (2 : ℝ)^j < |z.im| ∧ |z.im| ≤ (2 : ℝ)^(j+1)))
      (fun z hz => ((hZ z).mp (Finset.mem_filter.mp hz).1).1)
      (fun z hz => by simpa [m] using (Finset.mem_filter.mp hz).2.2)
    have hpj : 1 ≤ (2 : ℝ)^j := one_le_pow₀ (by norm_num)
    have hsize : 2 * (m : ℝ) + 1 ≤ 5 * (2 : ℝ)^j := by simp [m, pow_succ]; linarith
    have hm : (m : ℝ) + 2 ≤ 2 ^ (j+2) := by simp [m, pow_succ]; linarith
    have hlog : Real.log (q * ((m : ℝ) + 2)) ≤ D * ((j : ℝ) + 1) := by
      have h := Real.log_le_log (by positivity : 0 < (q : ℝ) * (m + 2))
        (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg q))
      rw [Real.log_mul (by positivity : (q : ℝ) ≠ 0) (by positivity : (2 : ℝ)^(j+2) ≠ 0), Real.log_pow] at h
      push_cast at h
      dsimp [D]
      nlinarith [mul_nonneg hlogq (Nat.cast_nonneg j), mul_nonneg hlog2 (Nat.cast_nonneg j)]
    have hn : 0 ≤ Real.log (q * ((m : ℝ)+2)) := Real.log_nonneg
      (one_le_mul_of_one_le_of_one_le hq (by linarith [Nat.cast_nonneg (α := ℝ) m]))
    refine hbound.trans ?_
    calc (2 * (m : ℝ) + 1) * (C * Real.log (q * ((m : ℝ) + 2)))
        ≤ (5 * 2 ^ j) * (C * (D * ((j : ℝ) + 1))) :=
          mul_le_mul hsize (mul_le_mul_of_nonneg_left hlog hC.le) (mul_nonneg hC.le hn) (by positivity)
      _ = _ := by ring

end AHVR.PrimeReconstruction
