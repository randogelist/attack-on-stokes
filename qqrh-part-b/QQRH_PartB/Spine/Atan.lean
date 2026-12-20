import QQRH_PartB.Spine.Enclosure

/-! The two consecutive arctangent sums in §04 enclose their common limit. -/

namespace QQRHPrimeRootArithmetic.PartB.Enclosure

open Filter Topology

theorem machinIdentity :
    16 * Real.arctan (1/5) - 4 * Real.arctan (1/239) = Real.pi := by
  rw [one_div, one_div]
  linarith only [Real.four_mul_arctan_inv_5_sub_arctan_inv_239]

theorem atanTracks (x : ℚ) (hx : 0 < x) (hx1 : x < 1) :
    Tracks (fun l => some (atanBounds l x)) (Real.arctan (x : ℝ)) := by
  have h₀ : 0 < (x : ℝ) := by exact_mod_cast hx
  have h₁ : (x : ℝ) < 1 := by exact_mod_cast hx1
  have hnorm : ‖(x : ℝ)‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos h₀]
  let t (i : ℕ) : ℝ := (x : ℝ) ^ (2 * i + 1) / (2 * (i : ℝ) + 1)
  have ha : Antitone t := by
    intro i j hij
    dsimp only [t]
    refine div_le_div₀ ?_ ?_ ?_ ?_
    · positivity
    · exact pow_le_pow_of_le_one h₀.le h₁.le (by omega)
    · positivity
    · have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
      linarith only [hij']
  have ht : Tendsto
      (fun l => ∑ i ∈ Finset.range l, (-1 : ℝ) ^ i * t i)
      atTop (𝓝 (Real.arctan (x : ℝ))) := by
    simpa only [t, ← mul_div_assoc, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one] using (Real.hasSum_arctan hnorm).tendsto_sum_nat
  have hc (l : ℕ) : (atanPartial l x : ℝ) =
      ∑ i ∈ Finset.range l, (-1 : ℝ) ^ i * t i := by
    unfold atanPartial
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [t]
    ring
  constructor
  · intro l _ a he
    have he' : atanBounds l x = a := Option.some.inj he
    subst a
    dsimp only [Encloses, atanBounds]
    simp only [Rat.cast_min, Rat.cast_max, hc]
    have lower := ha.alternating_series_le_tendsto ht
    have upper := ha.tendsto_le_alternating_series ht
    let k := l / 2
    have hparity : l = 2 * k ∨ l = 2 * k + 1 := by
      unfold k
      omega
    rcases hparity with h | h
    · rw [h]
      exact ⟨(min_le_left _ _).trans (lower k), (upper k).trans (le_max_right _ _)⟩
    · rw [h, show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
      exact ⟨(min_le_right _ _).trans (lower (k + 1)), (upper k).trans (le_max_left _ _)⟩
  · have hs : Tendsto (fun l => (atanPartial l x : ℝ))
        atTop (𝓝 (Real.arctan (x : ℝ))) := by
      simp only [hc]
      exact ht
    have hstep : Tendsto (fun l : ℕ => l + 1) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
    have hs' : Tendsto (fun l => (atanPartial (l + 1) x : ℝ))
        atTop (𝓝 (Real.arctan (x : ℝ))) := hs.comp hstep
    refine ⟨fun l => atanBounds l x, Eventually.of_forall (fun _ => rfl), ?_, ?_⟩
    · have h := hs.inf_nhds hs'
      rw [inf_idem] at h
      simpa only [atanBounds, Rat.cast_min] using h
    · have h := hs.sup_nhds hs'
      rw [sup_idem] at h
      simpa only [atanBounds, Rat.cast_max] using h

end QQRHPrimeRootArithmetic.PartB.Enclosure
