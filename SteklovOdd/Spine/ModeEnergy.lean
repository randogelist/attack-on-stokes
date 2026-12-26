import Spine.ModeDefs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

/-! Exact diagonal Dirichlet form for the odd carrier and real sidebands. -/

namespace SteklovOdd

open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

variable {r i j d l n : ℕ}

/-- The half-open band around an odd multiple contains both shifted cosine
indices and the corresponding sine indices, which are one smaller. -/
private def inBand (r l n : ℕ) : Prop :=
  modeFreq r l ≤ n + r ∧ n < modeFreq r l + r

private theorem band_base (hr : 0 < r) (l : ℕ) : inBand r l (modeFreq r l) := by
  unfold inBand
  omega

private theorem band_plus (hj : j < r) (hd : d ≤ 1) (l : ℕ) :
    inBand r l (modeFreq r l + j - d) := by
  unfold inBand
  omega

private theorem band_minus (hj : j < r) (hd : d ≤ 1) (l : ℕ) :
    inBand r l (modeFreq r l - j - d) := by
  unfold inBand
  omega

private theorem band_gap {m : ℕ} (h : l < m) :
    modeFreq r l + 2 * r ≤ modeFreq r m := by
  unfold modeFreq
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

private theorem band_unique {m : ℕ} (h : inBand r l n) (h' : inBand r m n) : l = m := by
  unfold inBand at h h'
  rcases lt_trichotomy l m with hlt | heq | hgt
  · have := band_gap (r := r) hlt
    omega
  · exact heq
  · have := band_gap (r := r) hgt
    omega

private theorem coeff_in_band {a : ℕ →₀ ℝ} {f : ℕ → ℕ} (g : ℝ → ℝ)
    (hf : ∀ t, inBand r t (f t)) (hn : inBand r l n) (hl : l ∈ a.support) :
    modeCoeffs a f g n = if f l = n then g (a l) else 0 := by
  rw [modeCoeffs, Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem l hl]
  · exact Finsupp.single_apply
  · intro t _ ht
    apply Finsupp.single_eq_of_ne
    intro he
    exact ht (band_unique (hf t) (he ▸ hn))

private theorem sideband_values {a : ℕ →₀ ℝ} (g h : ℝ → ℝ)
    (hi : 0 < i) (hir : i < r) (hj : 0 < j) (hjr : j < r) (hd : d ≤ 1)
    (hl : l ∈ a.support) :
    let b := modeCoeffs a (fun t => modeFreq r t + i - d) g +
      modeCoeffs a (fun t => modeFreq r t - i - d) h
    b (modeFreq r l + j - d) = (if i = j then g (a l) else 0) ∧
      b (modeFreq r l - j - d) = (if i = j then h (a l) else 0) := by
  have hr := le_modeFreq r l
  have e₁ : modeFreq r l + i - d = modeFreq r l + j - d ↔ i = j := by omega
  have e₂ : modeFreq r l - i - d = modeFreq r l - j - d ↔ i = j := by omega
  have ne₁ : modeFreq r l + i - d ≠ modeFreq r l - j - d := by omega
  have ne₂ : modeFreq r l - i - d ≠ modeFreq r l + j - d := by omega
  constructor
  · rw [Finsupp.add_apply, coeff_in_band g (band_plus hir hd) (band_plus hjr hd l) hl,
      coeff_in_band h (band_minus hir hd) (band_plus hjr hd l) hl]
    simp only [e₁, if_neg ne₂, add_zero]
  · rw [Finsupp.add_apply, coeff_in_band g (band_plus hir hd) (band_minus hjr hd l) hl,
      coeff_in_band h (band_minus hir hd) (band_minus hjr hd l) hl]
    simp only [e₂, if_neg ne₁, zero_add]

private theorem weighted_modes (a : ℕ →₀ ℝ) (f : ℕ → ℕ) (g : ℝ → ℝ) (w v : ℕ → ℝ) :
    (modeCoeffs a f g).sum (fun n x => w n * (x * v n)) =
      ∑ l ∈ a.support, w (f l) * (g (a l) * v (f l)) := by
  unfold modeCoeffs
  rw [← Finsupp.sum_finsetSum_index (h := fun n (x : ℝ) => w n * (x * v n))
    (by simp) (by intros; rw [add_mul, mul_add])]
  refine Finset.sum_congr rfl ?_
  intro t _
  exact Finsupp.sum_single_index (h := fun n (x : ℝ) => w n * (x * v n)) (by simp)

private theorem weighted_sides (a : ℕ →₀ ℝ) (f f' : ℕ → ℕ) (g g' : ℝ → ℝ) (w v : ℕ → ℝ) :
    (modeCoeffs a f g + modeCoeffs a f' g').sum (fun n x => w n * (x * v n)) =
      ∑ l ∈ a.support, (w (f l) * (g (a l) * v (f l)) +
        w (f' l) * (g' (a l) * v (f' l))) := by
  rw [Finsupp.sum_add_index' (h := fun n (x : ℝ) => w n * (x * v n))
    (by simp) (by intros; rw [add_mul, mul_add]), weighted_modes, weighted_modes,
    Finset.sum_add_distrib]

private theorem pair_base (p : TrigPoly) (r : ℕ) (a : ℕ →₀ ℝ) :
    energyPair p (baseMode r a) = Real.pi *
      ∑ l ∈ a.support, (modeFreq r l : ℝ) * (a l * p.1 (modeFreq r l)) := by
  simp only [energyPair, baseMode, Finsupp.sum_zero_index, add_zero]
  exact congrArg (Real.pi * ·) (weighted_modes a (modeFreq r) id (fun n => (n : ℝ)) p.1)

private theorem pair_cos (p : TrigPoly) (r : ℕ) (a : ℕ →₀ ℝ) (j : ℕ) :
    energyPair p (cosMode r a j) = Real.pi *
      ∑ l ∈ a.support, ((((modeFreq r l + j : ℕ) : ℝ) * (a l / 2 * p.1 (modeFreq r l + j))) +
        ((modeFreq r l - j : ℕ) : ℝ) * (a l / 2 * p.1 (modeFreq r l - j))) := by
  simp only [energyPair, cosMode, Finsupp.sum_zero_index, add_zero]
  exact congrArg (Real.pi * ·) (weighted_sides a (fun t => modeFreq r t + j)
    (fun t => modeFreq r t - j) (fun x => x / 2) (fun x => x / 2) (fun n => (n : ℝ)) p.1)

private theorem pair_sin (p : TrigPoly) (r : ℕ) (a : ℕ →₀ ℝ) (j : ℕ) :
    energyPair p (sinMode r a j) = Real.pi *
      ∑ l ∈ a.support,
        (((modeFreq r l + j - 1 + 1 : ℕ) : ℝ) * (a l / 2 * p.2 (modeFreq r l + j - 1)) +
         ((modeFreq r l - j - 1 + 1 : ℕ) : ℝ) * (-(a l / 2) * p.2 (modeFreq r l - j - 1))) := by
  simp only [energyPair, sinMode, Finsupp.sum_zero_index, zero_add]
  exact congrArg (Real.pi * ·) (weighted_sides a (fun t => modeFreq r t + j - 1)
    (fun t => modeFreq r t - j - 1) (fun x => x / 2) (fun x => -(x / 2))
    (fun n => ((n + 1 : ℕ) : ℝ)) p.2)

private theorem cos_values {a : ℕ →₀ ℝ} (hi : 0 < i) (hir : i < r)
    (hj : 0 < j) (hjr : j < r) (hl : l ∈ a.support) :
    (cosMode r a i).1 (modeFreq r l + j) = (if i = j then a l / 2 else 0) ∧
    (cosMode r a i).1 (modeFreq r l - j) = (if i = j then a l / 2 else 0) := by
  simpa only [cosMode, Nat.sub_zero] using
    sideband_values (fun x => x / 2) (fun x => x / 2) hi hir hj hjr (d := 0) (by decide) hl

private theorem sin_values {a : ℕ →₀ ℝ} (hi : 0 < i) (hir : i < r)
    (hj : 0 < j) (hjr : j < r) (hl : l ∈ a.support) :
    (sinMode r a i).2 (modeFreq r l + j - 1) = (if i = j then a l / 2 else 0) ∧
    (sinMode r a i).2 (modeFreq r l - j - 1) = (if i = j then -(a l / 2) else 0) :=
  sideband_values (fun x => x / 2) (fun x => -(x / 2)) hi hir hj hjr (d := 1) le_rfl hl

theorem energy_baseMode_formula (hr : 0 < r) (a : ℕ →₀ ℝ) :
    dirichletEnergy (baseMode r a) = Real.pi *
      ∑ l ∈ a.support, (modeFreq r l : ℝ) * (a l) ^ 2 := by
  rw [← energyPair_self, pair_base]
  refine congrArg (Real.pi * ·) (Finset.sum_congr rfl ?_)
  intro t ht
  have he : (baseMode r a).1 (modeFreq r t) = a t := by
    change modeCoeffs a (modeFreq r) id (modeFreq r t) = a t
    simpa using coeff_in_band id (band_base hr) (band_base hr t) ht
  rw [he, pow_two]

theorem energy_baseMode (hr : 0 < r) (a : ℕ →₀ ℝ) :
    dirichletEnergy (baseMode r a) = (r : ℝ) * dirichletEnergy (baseMode 1 a) := by
  rw [energy_baseMode_formula hr, energy_baseMode_formula (by decide : 0 < 1),
    mul_left_comm (r : ℝ) Real.pi, Finset.mul_sum (s := a.support) (a := (r : ℝ))]
  refine congrArg (Real.pi * ·) (Finset.sum_congr rfl ?_)
  intro t _
  simp only [modeFreq, mul_one, Nat.cast_mul]
  ring

theorem energy_cosMode (hj : 0 < j) (hjr : j < r) (a : ℕ →₀ ℝ) :
    dirichletEnergy (cosMode r a j) = dirichletEnergy (baseMode r a) / 2 := by
  rw [← energyPair_self, pair_cos, energy_baseMode_formula (hj.trans hjr),
    mul_div_assoc, Finset.sum_div]
  refine congrArg (Real.pi * ·) (Finset.sum_congr rfl ?_)
  intro t ht
  obtain ⟨hp, hm⟩ := cos_values hj hjr hj hjr ht
  rw [if_pos (rfl : j = j)] at hp hm
  rw [hp, hm]
  rw [Nat.cast_add, Nat.cast_sub (hjr.le.trans (le_modeFreq r t))]
  ring

theorem energy_sinMode (hj : 0 < j) (hjr : j < r) (a : ℕ →₀ ℝ) :
    dirichletEnergy (sinMode r a j) = dirichletEnergy (baseMode r a) / 2 := by
  rw [← energyPair_self, pair_sin, energy_baseMode_formula (hj.trans hjr),
    mul_div_assoc, Finset.sum_div]
  refine congrArg (Real.pi * ·) (Finset.sum_congr rfl ?_)
  intro t ht
  obtain ⟨hp, hm⟩ := sin_values hj hjr hj hjr ht
  have hr := le_modeFreq r t
  have h₁ : 1 ≤ modeFreq r t + j := by omega
  have h₂ : 1 ≤ modeFreq r t - j := by omega
  rw [if_pos (rfl : j = j)] at hp hm
  rw [hp, hm]
  rw [Nat.sub_add_cancel h₁, Nat.sub_add_cancel h₂,
    Nat.cast_add, Nat.cast_sub (hjr.le.trans hr)]
  ring

theorem energyPair_baseMode_cosMode (hj : 0 < j) (hjr : j < r) (a : ℕ →₀ ℝ) :
    energyPair (baseMode r a) (cosMode r a j) = 0 := by
  rw [pair_cos]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero ?_)
  intro t ht
  have h := band_base (hj.trans hjr)
  have he₁ := coeff_in_band id h (band_plus hjr (d := 0) (by decide) t) ht
  have he₂ := coeff_in_band id h (band_minus hjr (d := 0) (by decide) t) ht
  have hr := le_modeFreq r t
  have h₁ : modeFreq r t ≠ modeFreq r t + j := by omega
  have h₂ : modeFreq r t ≠ modeFreq r t - j := by omega
  simp only [Nat.sub_zero, if_neg h₁, if_neg h₂] at he₁ he₂
  simp only [baseMode, he₁, he₂, mul_zero, add_zero]

theorem energyPair_cosMode_cosMode (hi : 0 < i) (hir : i < r)
    (hj : 0 < j) (hjr : j < r) (hne : i ≠ j) (a : ℕ →₀ ℝ) :
    energyPair (cosMode r a i) (cosMode r a j) = 0 := by
  rw [pair_cos]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero ?_)
  intro t ht
  obtain ⟨hp, hm⟩ := cos_values hi hir hj hjr ht
  simp only [hp, hm, if_neg hne, mul_zero, add_zero]

theorem energyPair_sinMode_sinMode (hi : 0 < i) (hir : i < r)
    (hj : 0 < j) (hjr : j < r) (hne : i ≠ j) (a : ℕ →₀ ℝ) :
    energyPair (sinMode r a i) (sinMode r a j) = 0 := by
  rw [pair_sin]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero ?_)
  intro t ht
  obtain ⟨hp, hm⟩ := sin_values hi hir hj hjr ht
  simp only [hp, hm, if_neg hne, mul_zero, add_zero]

theorem energyPair_baseMode_sinMode (r : ℕ) (a : ℕ →₀ ℝ) (j : ℕ) :
    energyPair (baseMode r a) (sinMode r a j) = 0 := by
  simp [pair_sin, baseMode]

theorem energyPair_cosMode_sinMode (r : ℕ) (a : ℕ →₀ ℝ) (i j : ℕ) :
    energyPair (cosMode r a i) (sinMode r a j) = 0 := by
  simp [pair_sin, cosMode]

end SteklovOdd
