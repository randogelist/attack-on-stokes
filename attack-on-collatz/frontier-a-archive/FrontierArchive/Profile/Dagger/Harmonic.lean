import FrontierArchive.Profile.FocusedImports

/-!
Finite harmonic measures.  The cutoff convention is `n < X`; the term at
zero is zero.  This convention makes a vacant half-open interval give an
exact identity between its endpoint masses.
-/

noncomputable section
open Filter
open scoped BigOperators Topology

namespace DaggerMazur

def H (X : ℕ) : ℝ := ∑ n ∈ Finset.range X, (n : ℝ)⁻¹

def mass (F : ℕ → Prop) (X : ℕ) : ℝ := by
  classical
  exact ∑ n ∈ Finset.range X, if F n then (n : ℝ)⁻¹ else 0

def density (F : ℕ → Prop) (X : ℕ) : ℝ := mass F X / H X

def logDensityExists (F : ℕ → Prop) : Prop :=
  ∃ l : ℝ, Tendsto (density F) atTop (𝓝 l)

theorem H_nonneg (X : ℕ) : 0 ≤ H X := by
  exact Finset.sum_nonneg fun n _ => inv_nonneg.mpr (Nat.cast_nonneg n)

theorem H_pos {X : ℕ} (hX : 2 ≤ X) : 0 < H X := by
  have hmem : 1 ∈ Finset.range X := by simp only [Finset.mem_range]; omega
  have h : (1 : ℝ) ≤ H X := by
    simpa [H] using
      (Finset.single_le_sum
        (f := fun n : ℕ => (n : ℝ)⁻¹)
        (fun n _ => inv_nonneg.mpr (Nat.cast_nonneg n)) hmem)
  linarith

theorem H_step (X : ℕ) : H (X + 1) = H X + (X : ℝ)⁻¹ := by
  simp only [H, Finset.sum_range_succ]

theorem H_succ (X : ℕ) : H (X + 1) = (harmonic X : ℝ) := by
  induction X with
  | zero => norm_num [H, harmonic]
  | succ X ih =>
      rw [H_step, ih, harmonic_succ]
      push_cast; rfl

theorem H_eq_harmonic_sub_inv (X : ℕ) :
    H X = (harmonic X : ℝ) - (X : ℝ)⁻¹ := by
  have h := H_step X
  rw [H_succ] at h
  linarith

theorem log_le_H (X : ℕ) : Real.log (X : ℝ) ≤ H X := by
  cases X with
  | zero => simp [H]
  | succ X =>
      rw [H_succ]
      simpa only [Nat.succ_eq_add_one] using log_add_one_le_harmonic X

theorem H_tendsto_atTop : Tendsto H atTop atTop := by
  apply tendsto_atTop.2
  intro b
  have hl : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually (eventually_ge_atTop b)] with n hn
  exact hn.trans (log_le_H n)

theorem H_sub_log_tendsto :
    Tendsto (fun n : ℕ => H n - Real.log (n : ℝ)) atTop
      (𝓝 Real.eulerMascheroniConstant) := by
  have h := Real.tendsto_harmonic_sub_log.sub
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  have heq :
      (fun n : ℕ => ((harmonic n : ℝ) - Real.log (n : ℝ)) - (n : ℝ)⁻¹) =
      (fun n : ℕ => H n - Real.log (n : ℝ)) := by
    funext n
    rw [H_eq_harmonic_sub_inv]
    ring
  rw [heq] at h
  simpa only [sub_zero] using h

theorem H_pow_div_tendsto {b : ℕ} (hb : 1 < b) :
    Tendsto (fun k : ℕ => H (b ^ k) / (k : ℝ)) atTop
      (𝓝 (Real.log (b : ℝ))) := by
  have hp : Tendsto (fun k : ℕ => b ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hb
  have he := H_sub_log_tendsto.comp hp
  have hz := he.mul (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hs := hz.add
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => Real.log (b : ℝ)) atTop
      (𝓝 (Real.log (b : ℝ))))
  have hs' : Tendsto
      (fun k : ℕ => (H (b ^ k) - Real.log ((b ^ k : ℕ) : ℝ)) *
        (k : ℝ)⁻¹ + Real.log (b : ℝ)) atTop (𝓝 (Real.log (b : ℝ))) := by
    simpa only [Function.comp_apply, mul_zero, zero_add] using hs
  apply hs'.congr'
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  rw [Nat.cast_pow, Real.log_pow]
  field_simp [hk0]; ring

theorem mass_nonneg (F : ℕ → Prop) (X : ℕ) : 0 ≤ mass F X := by
  classical
  unfold mass
  apply Finset.sum_nonneg
  intro n hn
  split_ifs <;> positivity

theorem mass_le_H (F : ℕ → Prop) (X : ℕ) : mass F X ≤ H X := by
  classical
  unfold mass H
  apply Finset.sum_le_sum
  intro n hn
  split_ifs
  · exact le_rfl
  · positivity

theorem mass_mono_set {F G : ℕ → Prop} (hFG : ∀ n, F n → G n) (X : ℕ) :
    mass F X ≤ mass G X := by
  classical
  unfold mass
  apply Finset.sum_le_sum
  intro n hn
  by_cases hF : F n
  · simp [hF, hFG n hF]
  · simp only [hF, if_false]
    split_ifs <;> positivity

theorem density_nonneg (F : ℕ → Prop) (X : ℕ) : 0 ≤ density F X :=
  div_nonneg (mass_nonneg F X) (H_nonneg X)

theorem density_mul_H (F : ℕ → Prop) (X : ℕ) :
    density F X * H X = mass F X := by
  by_cases h : H X = 0
  · have hm : mass F X = 0 := le_antisymm (by simpa [h] using mass_le_H F X)
      (mass_nonneg F X)
    simp [density, h, hm]
  · exact div_mul_cancel₀ _ h

theorem mass_gap_eq {F : ℕ → Prop} {U V : ℕ} (hUV : U ≤ V)
    (hgap : ∀ n, U ≤ n → n < V → ¬ F n) : mass F U = mass F V := by
  classical
  unfold mass
  apply Finset.sum_subset (Finset.range_mono hUV)
  intro n hnV hnU
  simp only [Finset.mem_range] at hnV hnU
  simp [hgap n (by omega) hnV]

theorem mass_false (X : ℕ) : mass (fun _ => False) X = 0 := by
  simp [mass]

theorem density_false (X : ℕ) : density (fun _ => False) X = 0 := by
  simp [density, mass_false]

end DaggerMazur
