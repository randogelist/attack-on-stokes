import OldroydBConcentration.Spine.Specialization

/-! A sequence meeting the common-shift condition but with zero T mass. -/
namespace OldroydBConcentration
noncomputable section
open Finset
open scoped Classical

theorem no_far_mass {N D H : ℕ} (h : N ≤ H) (t : ℝ) (x : ℕ → ℝ)
    (cut : ∀ i, N < i → x i = 0) : X N x D H t = 0 := by
  unfold X
  refine sum_eq_zero fun n hn => ?_
  have hp := (mem_Icc.mp hn).1
  have hh : N ≤ H*n := h.trans (by simpa using Nat.mul_le_mul_left H hp)
  refine mul_eq_zero.mpr (Or.inr ?_)
  split
  · refine sum_eq_zero fun J hj => ?_
    apply if_neg
    rintro ⟨_, ⟨i, hi, hfar⟩, _⟩
    obtain ⟨a,l,_,_,he,hne,_⟩ := run_spec N n x hp cut hj
    rw [he] at hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    exact hne k (mem_range.mp hk) (cut _ (lt_of_le_of_lt hh hfar))
  · rfl

/-- Rescale the half-amplitude example by two for integral sums. -/
def amplitude2 (i : ℕ) : ℕ :=
  if 0 < i ∧ i ≤ 20 then (if i = 1 ∨ i = 20 then 1 else 2) else 0

def sample (i : ℕ) : ℝ :=
  (amplitude2 i : ℝ) / ((i : ℝ) * Real.sqrt i)

theorem sample_nonneg (i : ℕ) : 0 ≤ sample i := by
  unfold sample
  positivity

theorem sample_cut (i : ℕ) (h : 20 < i) : sample i = 0 := by
  simp [sample, amplitude2, not_le.mpr h]

theorem sample_pos (i : ℕ) (hi : 0 < i) (h : i ≤ 20) : 0 < sample i := by
  have ha : 0 < amplitude2 i := by
    simp only [amplitude2, if_pos (And.intro hi h)]
    split <;> decide
  unfold sample
  exact div_pos (by exact_mod_cast ha) (by positivity)

private theorem sample_amplitude (i : ℕ) (hi : 0 < i) :
    u sample i = (amplitude2 i : ℝ) := by
  have h : (i : ℝ) * Real.sqrt i ≠ 0 := by positivity
  unfold u sample
  rw [mul_comm, div_mul_cancel₀ _ h]

set_option maxHeartbeats 600000 in
theorem sample_energy : E3 20 sample = 74 := by
  rw [← energy_eq]
  have h : (∑ i ∈ Icc 1 20, amplitude2 i ^ 2) = 74 := by decide +kernel
  calc
    energy sample (Icc 1 20) = ∑ i ∈ Icc 1 20, (amplitude2 i : ℝ) ^ 2 := by
      unfold energy
      exact sum_congr rfl fun i hi => by rw [sample_amplitude i (mem_Icc.mp hi).1]
    _ = 74 := by exact_mod_cast h

set_option maxHeartbeats 600000 in
theorem sample_corr : corr sample 1 (Icc 1 20) = 72 := by
  have h : (∑ i ∈ Icc 1 20, amplitude2 i * amplitude2 (i+1)) = 72 := by decide +kernel
  calc
    corr sample 1 (Icc 1 20) =
        ∑ i ∈ Icc 1 20, (amplitude2 i : ℝ) * (amplitude2 (i+1) : ℝ) := by
      unfold corr
      refine sum_congr rfl fun i hi => ?_
      rw [sample_amplitude i (mem_Icc.mp hi).1, sample_amplitude (i+1) (by omega)]
    _ = 72 := by exact_mod_cast h

private theorem sample_high :
    (19/20 : ℝ) * E3 20 sample < corr sample 1 (Icc 1 20) := by
  rw [sample_energy, sample_corr]
  norm_num

/-- The unit shift has the entire support as a single maximal run. -/
theorem sample_run : Icc 1 20 ∈ runs 20 1 sample := by
  have hit : ∃ J ∈ runs 20 1 sample, 1 ∈ J := by
    let f : ℕ → ℝ := fun i => if i = 1 then 1 else 0
    have hf : ∀ i, sample i = 0 → f i = 0 := by
      intro i hi
      have hne : i ≠ 1 := by
        intro he
        subst i
        exact (sample_pos 1 (by decide) (by decide)).ne' hi
      exact if_neg hne
    have hs := sum_runs 20 1 sample f (by decide) hf
    by_contra! hnone
    have hz : (∑ J ∈ runs 20 1 sample, ∑ i ∈ J, f i) = 0 := by
      refine sum_eq_zero fun J hj => sum_eq_zero fun i hi => ?_
      have hne : i ≠ 1 := by
        intro he
        exact hnone J hj (he ▸ hi)
      exact if_neg hne
    rw [hz] at hs
    norm_num [f, Finset.sum_ite_eq', Finset.mem_Icc] at hs
  obtain ⟨J, hj, h1⟩ := hit
  obtain ⟨a, l, ha, _, he, hnz, hz⟩ := run_spec 20 1 sample (by decide) sample_cut hj
  rw [he] at h1
  obtain ⟨k, _, hk⟩ := mem_image.mp h1
  have ha1 : a = 1 := by omega
  subst a
  have hl : l = 20 := by
    apply le_antisymm
    · by_contra! h
      exact hnz 20 h (sample_cut (1 + 20*1) (by decide))
    · by_contra! h
      exact (sample_pos (1 + l*1) (by omega) (by omega)).ne' hz
  subst l
  have heq : J = Icc 1 20 := by
    ext i
    rw [he, mem_image, mem_Icc]
    constructor
    · rintro ⟨j, hj', rfl⟩
      have := mem_range.mp hj'
      omega
    · intro hi
      exact ⟨i - 1, mem_range.mpr (by omega), by omega⟩
  rwa [← heq]

/-- The old test counts positive mass on this sequence. -/
theorem sample_published_pos : 0 < publishedMass 20 sample := by
  unfold publishedMass
  apply Finset.sum_pos'
  · intro n _
    refine mul_nonneg (sample_nonneg n) ?_
    split
    · refine sum_nonneg fun J _ => ?_
      split
      · exact sum_nonneg fun _ _ => sq_nonneg _
      · exact le_rfl
    · exact le_rfl
  · refine ⟨1, mem_Icc.mpr ⟨le_rfl, by decide⟩, ?_⟩
    rw [if_pos sample_high]
    refine mul_pos (sample_pos 1 (by decide) (by decide)) ?_
    apply Finset.sum_pos'
    · intro J _
      split
      · exact sum_nonneg fun _ _ => sq_nonneg _
      · exact le_rfl
    · refine ⟨Icc 1 20, sample_run, ?_⟩
      have hcard : 18 ≤ (Icc (1 : ℕ) 20).card := by decide +kernel
      rw [if_pos hcard, energy_eq, sample_energy]
      norm_num

/-- The explicit witnesses are shift one and first index one. -/
theorem separation_T :
    (∀ i, 0 ≤ sample i) ∧ (∀ i, 20 < i → sample i = 0) ∧
    0 < sample 1 ∧ (19/20 : ℝ) * E3 20 sample < corr sample 1 (Icc 1 20) ∧
    (∀ k : ℕ, k < 18 → 0 < sample (1 + k*1)) ∧
    Icc 1 20 ∈ runs 20 1 sample ∧ 0 < publishedMass 20 sample ∧
    X 20 sample 18 20 (19/20) = 0 := by
  refine ⟨sample_nonneg, sample_cut, sample_pos 1 (by decide) (by decide), sample_high,
    ?_, sample_run, sample_published_pos, no_far_mass le_rfl _ sample sample_cut⟩
  intro k hk
  apply sample_pos <;> omega

theorem separation :
    (∃ n ∈ Icc 1 20, 0 < sample n ∧
      (19/20 : ℝ) * E3 20 sample < corr sample n (Icc 1 20) ∧
      ∃ i : ℕ, 1 ≤ i ∧ ∀ k : ℕ, k < 18 → 0 < sample (i + k*n)) ∧
    X 20 sample 18 20 (19/20) = 0 := by
  obtain ⟨_, _, hp, hc, hr, _, _, hz⟩ := separation_T
  exact ⟨⟨1, mem_Icc.mpr ⟨le_rfl, by decide⟩, hp, hc, 1, le_rfl, hr⟩, hz⟩

/-- Strict separation also holds after normalizing both masses. -/
theorem separation_share :
    share 20 sample 18 20 (19/20) = 0 ∧
      0 < publishedMass 20 sample / (A 20 sample * E3 20 sample) := by
  have ha : 0 < A 20 sample := by
    unfold A
    exact Finset.sum_pos' (fun i _ => sample_nonneg i)
      ⟨1, mem_Icc.mpr ⟨le_rfl, by decide⟩, sample_pos 1 (by decide) (by decide)⟩
  constructor
  · unfold share
    rw [separation.2, zero_div]
  · exact div_pos sample_published_pos (mul_pos ha (by rw [sample_energy]; norm_num))

end
end OldroydBConcentration
