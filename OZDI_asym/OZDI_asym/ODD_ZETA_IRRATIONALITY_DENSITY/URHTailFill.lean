import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHReflection
import Mathlib.Analysis.SpecificLimits.Normed

/-! Complete a tail of homogeneous half-scale rows by a finite correction. -/

noncomputable section

namespace Secondgen.Admission.OddURH

def KernelRow (d : ℕ → ℂ) (m : ℕ) : Prop :=
  HasSum (fun j : ℕ => ((2 * j + 2).choose (2 * m + 1) : ℂ) *
    (1 / 2 : ℂ) ^ (2 * j + 2) * d j) 0

private def fillCoeff (m j : ℕ) : ℂ :=
  ((2 * j + 2).choose (2 * m + 1) : ℂ) * (1 / 2 : ℂ) ^ (2 * j + 2)

private theorem fill_diagonal (m : ℕ) : fillCoeff m m ≠ 0 := by
  have hc : 0 < (2 * m + 2).choose (2 * m + 1) := Nat.choose_pos (by omega)
  unfold fillCoeff
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hc.ne')
    (pow_ne_zero _ (by norm_num : (1 / 2 : ℂ) ≠ 0))

private theorem fill_below {m n : ℕ} (h : n < m) : fillCoeff m n = 0 := by
  have he : (2 * n + 2).choose (2 * m + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  rw [fillCoeff, he, Nat.cast_zero, zero_mul]

private theorem fill_geometric (p : ℕ) :
    Summable (fun n : ℕ => (n.choose p : ℝ) * (1 / 2 : ℝ) ^ n) := by
  have hr : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num [Real.norm_eq_abs]
  rw [← summable_nat_add_iff p]
  refine ((summable_choose_mul_geometric_of_norm_lt_one p hr).mul_right
    ((1 / 2 : ℝ) ^ p)).congr ?_
  intro n
  rw [pow_add, mul_assoc]

private theorem fill_summable {d : ℕ → ℂ} {B : ℝ} (hb : ∀ j, ‖d j‖ ≤ B) (m : ℕ) :
    Summable (fun j => fillCoeff m j * d j) := by
  have hi : Function.Injective (fun j : ℕ => 2 * j + 2) := by
    intro i j h
    change 2 * i + 2 = 2 * j + 2 at h
    omega
  have hs := ((fill_geometric (2 * m + 1)).comp_injective hi).mul_right B
  refine Summable.of_norm_bounded hs ?_
  intro j
  simp only [fillCoeff, norm_mul, norm_pow, Complex.norm_natCast, norm_div,
    norm_one, Complex.norm_two, Function.comp_apply]
  exact mul_le_mul_of_nonneg_left (hb j) (by positivity)

private def fillSpike (n : ℕ) (u : ℂ) (j : ℕ) : ℂ := if j = n then u else 0

private theorem fill_spike_row (m n : ℕ) (u : ℂ) :
    HasSum (fun j => fillCoeff m j * fillSpike n u j) (fillCoeff m n * u) := by
  refine (hasSum_ite_eq n (fillCoeff m n * u)).congr_fun ?_
  intro j
  by_cases hj : j = n <;> simp [fillSpike, hj]

private theorem fill_subtract {d : ℕ → ℂ} {m n : ℕ} {u : ℂ}
    (hs : HasSum (fun j => fillCoeff m j * d j) (fillCoeff m n * u)) :
    KernelRow (fun j => d j - fillSpike n u j) m := by
  change HasSum (fun j => fillCoeff m j * (d j - fillSpike n u j)) 0
  simpa only [mul_sub, sub_self] using hs.sub (fill_spike_row m n u)

/-- Repair row N by changing only coordinate N. All later rows are unchanged. -/
private theorem fill_one {d : ℕ → ℂ} {B : ℝ} (hb : ∀ j, ‖d j‖ ≤ B) (N : ℕ)
    (ho : ∀ m, N + 1 ≤ m → KernelRow d m) :
    ∃ u : ℂ, ∀ m, N ≤ m → KernelRow (fun j => d j - fillSpike N u j) m := by
  let S := ∑' j, fillCoeff N j * d j
  let u := S / fillCoeff N N
  have hu : fillCoeff N N * u = S := by
    unfold u
    rw [mul_comm, div_mul_cancel₀ _ (fill_diagonal N)]
  refine ⟨u, ?_⟩
  intro m hm
  refine fill_subtract (d := d) (m := m) (n := N) (u := u) ?_
  rcases eq_or_lt_of_le hm with he | hlt
  · subst m
    rw [hu]
    exact (fill_summable hb N).hasSum
  · rw [fill_below hlt, zero_mul]
    exact ho m hlt

/-- A bounded sequence satisfying all rows from N onward agrees from N
onward with a solution of all the homogeneous half-scale equations. -/
theorem fill_head {d : ℕ → ℂ} {B : ℝ} (hb : ∀ j, ‖d j‖ ≤ B) (N : ℕ)
    (ho : ∀ m, N ≤ m → KernelRow d m) :
    ∃ a : ℕ → ℂ, (∀ j, N ≤ j → a j = 0) ∧ (∀ m, KernelRow (fun j => d j - a j) m) := by
  induction N generalizing d B with
  | zero =>
    refine ⟨fun _ => 0, fun _ _ => rfl, ?_⟩
    intro m
    simpa only [sub_zero] using ho m (Nat.zero_le m)
  | succ N ih =>
    obtain ⟨u, hu⟩ := fill_one hb N ho
    let e : ℕ → ℂ := fun j => d j - fillSpike N u j
    have he : ∀ j, ‖e j‖ ≤ B + ‖u‖ := by
      intro j
      refine (norm_sub_le (d j) (fillSpike N u j)).trans (add_le_add (hb j) ?_)
      unfold fillSpike
      split
      · exact le_rfl
      · rw [norm_zero]
        exact norm_nonneg _
    obtain ⟨a, ha, hr⟩ := ih (d := e) (B := B + ‖u‖) he hu
    refine ⟨fun j => fillSpike N u j + a j, ?_, ?_⟩
    · intro j hj
      have hne : j ≠ N := by omega
      simp only [fillSpike, if_neg hne, ha j (by omega), add_zero]
    · intro m
      simpa only [e, sub_add_eq_sub_sub] using hr m

#print axioms fill_head

end Secondgen.Admission.OddURH

end
