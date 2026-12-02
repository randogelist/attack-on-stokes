import Development.AbelianVarietyTheory.Proofs.GlobalInterpolation.FinsumMemLeOfSubset
import Mathlib.NumberTheory.Harmonic.Bounds

/-! Bound reciprocal zero mass by counting positive and negative unit windows,
then summing their contributions with the harmonic bound. -/

noncomputable section

namespace AHVR.PrimeReconstruction

theorem reciprocalMass_of_unitWindows {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (T : ℝ) (Z : Finset ℂ), 0 ≤ T →
      (∀ z ∈ Z, χ.LFunction z = 0 ∧ z.re = 1/2 ∧ |z.im| ≤ T) →
      (∑ z ∈ Z, (analyticOrderNatAt χ.LFunction z : ℝ) / ‖z‖) ≤
        M * Real.log (q * (T+2)) * (1 + Real.log (T+1)) := by
  classical
  obtain ⟨C, hC, hwin⟩ := GlobalTheory.ZeroWindow.count_zeros_window
  refine ⟨4*C, by positivity, ?_⟩
  intro T Z hT hZ
  let ord (z : ℂ) : ℝ := analyticOrderNatAt χ.LFunction z
  let key (z : ℂ) := ⌊|z.im|⌋₊
  let K := ⌊T⌋₊ + 1
  let B := C * Real.log (q * (T+2))
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hB : 0 ≤ B := mul_nonneg hC.le (Real.log_nonneg (by nlinarith only [hq, hT, mul_nonneg (Nat.cast_nonneg q) hT]))
  have hbox (t : ℝ) (ht : |t| ≤ T) (F : Finset ℂ) (hF : F ⊆ Z)
      (hd : ∀ z ∈ F, |z.im-t| ≤ 1) : ∑ z ∈ F, ord z ≤ B := by
    obtain ⟨hf, hcount⟩ := hwin q χ hp t
    rw [finsum_mem_eq_finite_toFinset_sum _ hf] at hcount
    have hsub : F ⊆ hf.toFinset := by
      intro z hz
      obtain ⟨hv, hr, _⟩ := hZ z (hF hz)
      exact hf.mem_toFinset.mpr ⟨by linarith, by linarith, hd z hz, hv⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)).trans
      (hcount.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by gcongr)) hC.le))
  have hmap (z) (hz : z ∈ Z) : key z ∈ Finset.range K :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (hZ z hz).2.2))
  rw [← Finset.sum_fiberwise_of_maps_to hmap (fun z => ord z / ‖z‖)]
  have hshell (n : ℕ) (hn : n ∈ Finset.range K) :
      ∑ z ∈ Z.filter (fun z => key z = n), ord z / ‖z‖ ≤ (4 * B) * (1 / (n+1 : ℝ)) := by
    let F := Z.filter (fun z => key z = n)
    have hF : F ⊆ Z := Finset.filter_subset _ _
    have hfloor (z) (hz : z ∈ F) : (n : ℝ) ≤ |z.im| ∧ |z.im| < n+1 := by
      rw [← (Finset.mem_filter.mp hz).2]
      exact ⟨Nat.floor_le (abs_nonneg _), Nat.lt_floor_add_one _⟩
    have hnT : (n : ℝ) ≤ T := (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hn))).trans (Nat.floor_le hT)
    have hc : ∑ z ∈ F, ord z ≤ 2*B := by
      rw [← Finset.sum_filter_add_sum_filter_not F (fun z => 0 ≤ z.im)]
      have hpos := hbox n (by simpa using hnT) (F.filter (fun z => 0 ≤ z.im)) ((Finset.filter_subset _ _).trans hF) (fun z hz => by
        obtain ⟨hz, hsign⟩ := Finset.mem_filter.mp hz
        have h := hfloor _ hz
        rw [abs_of_nonneg hsign] at h
        exact abs_le.mpr ⟨by linarith, by linarith⟩)
      have hneg := hbox (-(n : ℝ)) (by simpa using hnT) (F.filter (fun z => ¬0 ≤ z.im)) ((Finset.filter_subset _ _).trans hF) (fun z hz => by
        obtain ⟨hz, hsign⟩ := Finset.mem_filter.mp hz
        have h := hfloor _ hz
        rw [abs_of_nonpos (le_of_not_ge hsign)] at h
        exact abs_le.mpr ⟨by linarith, by linarith⟩)
      linarith only [hpos, hneg]
    calc
      _ ≤ ∑ z ∈ F, ord z / (((n : ℝ)+1)/2) := Finset.sum_le_sum fun z hz => by
        apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        have h₁ := Complex.abs_re_le_norm z
        rw [(hZ z (hF hz)).2.1, abs_of_pos (by norm_num : (0 : ℝ) < 1/2)] at h₁
        have h₂ := (hfloor z hz).1.trans (Complex.abs_im_le_norm z)
        cases n with
        | zero => norm_num at *; linarith only [h₁]
        | succ k => push_cast at *; linarith only [h₂, Nat.cast_nonneg k (α := ℝ)]
      _ = (∑ z ∈ F, ord z) / (((n : ℝ)+1)/2) := by rw [Finset.sum_div]
      _ ≤ (2*B) / (((n : ℝ)+1)/2) := div_le_div_of_nonneg_right hc (by positivity)
      _ = _ := by field_simp; ring
  have hh : ∑ n ∈ Finset.range K, 1 / ((n : ℝ)+1) ≤ 1 + Real.log (T+1) := by
    calc
      _ = (harmonic K : ℝ) := by simp [harmonic]
      _ ≤ 1 + Real.log K := harmonic_le_one_add_log K
      _ ≤ _ := by
        apply add_le_add le_rfl (Real.log_le_log (by dsimp [K]; positivity) _)
        dsimp only [K]; push_cast; linarith only [Nat.floor_le hT]
  calc
    _ ≤ ∑ n ∈ Finset.range K, (4*B)*(1/((n : ℝ)+1)) := Finset.sum_le_sum hshell
    _ = (4*B)*∑ n ∈ Finset.range K, 1/((n : ℝ)+1) := (Finset.mul_sum ..).symm
    _ ≤ (4*B)*(1+Real.log (T+1)) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by dsimp [B]; ring

end AHVR.PrimeReconstruction
