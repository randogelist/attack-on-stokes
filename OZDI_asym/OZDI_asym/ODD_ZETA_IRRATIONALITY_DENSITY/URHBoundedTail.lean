import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHTailSamples

/-!
# Exactly one ambiguity under bounded differences

For a sequence supported on a finite initial segment, a bounded binomial
transform forces every coefficient after the first to vanish.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

open Filter OZDIAsym.OddDensity

private theorem constant_step_zero {f : ℕ → ℂ} {c : ℂ} {C : ℝ} (hb : ∀ k, ‖f k‖ ≤ C)
    (hs : ∀ k, f k - f (k+1) = c) : c = 0 := by
  have he (k : ℕ) : f 0 - f k = (k:ℂ)*c := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← ih, ← hs k]
      ring
  by_contra hn
  have hp := norm_pos_iff.mpr hn
  obtain ⟨k,hk⟩ := exists_nat_gt ((C+C)/‖c‖)
  have hl := (div_lt_iff₀ hp).mp hk
  have hu := (norm_sub_le (f 0) (f k)).trans (add_le_add (hb 0) (hb k))
  rw [he, norm_mul, Complex.norm_natCast] at hu
  exact hl.not_ge hu

theorem finite_delta_bounded {d : ℕ → ℂ} {C : ℝ} (N : ℕ)
    (hf : ∀ j, N ≤ j → d j = 0) (hd : ∀ k, ‖delta d k‖ ≤ C) :
    ∀ j, d (j+1) = 0 := by
  induction N generalizing d C with
  | zero => exact fun j => hf _ (Nat.zero_le _)
  | succ N ih =>
    let e := fun j => d (j+1)
    have hbe : ∀ k, ‖delta e k‖ ≤ C+C := by
      intro k
      unfold e
      rw [delta_shift_one]
      exact (norm_sub_le _ _).trans (add_le_add (hd k) (hd (k+1)))
    have hh := ih (d := e) (fun j hj => hf (j+1) (Nat.succ_le_succ hj)) hbe
    have hc (k : ℕ) : delta e k = e 0 := by
      rw [delta, Finset.sum_range_succ']
      simp [hh]
    have hz : e 0 = 0 := constant_step_zero hd (fun k => (delta_shift_one d k).symm.trans (hc k))
    intro j
    cases j with
    | zero => exact hz
    | succ j => exact hh j

def BoundedTail (y : ℕ → ℝ) : Prop :=
  (∀ j, 0 ≤ y j) ∧ (∀ᶠ m : ℕ in atTop, HalfRow y m) ∧ DirectBound y

theorem centered_bounded_tail : BoundedTail centered :=
  ⟨centered_tail.1, centered_tail.2.1, centered_direct_bound⟩

theorem determined_positive {y : ℕ → ℝ} (h : BoundedTail y) {j : ℕ} (hj : 0 < j) :
    y j = centered j := by
  obtain ⟨hn, hr, C, hC⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.mp hr
  obtain ⟨A,hA⟩ := tail_bound hn N hN
  obtain ⟨B,hB⟩ := centered_bounded
  obtain ⟨D,hD⟩ := centered_direct_bound
  let d := fun i => ((y i - centered i : ℝ) : ℂ)
  have hb (i : ℕ) : ‖d i‖ ≤ A+B := by
    dsimp only [d]
    rw [Complex.ofReal_sub]
    refine (norm_sub_le _ _).trans ?_
    simp only [Complex.norm_real, Real.norm_eq_abs]
    exact add_le_add (hA i) (hB i)
  have hd (k : ℕ) : ‖delta d k‖ ≤ C+D := by
    dsimp only [d]
    rw [direct_difference]
    exact (norm_sub_le _ _).trans (add_le_add (hC k) (hD k))
  have hs := eventual_kernel_support hb hd N
    fun m hm => half_difference (hN m hm) (centered_half_rows m)
  have hz : d j = 0 := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    exact finite_delta_bounded N hs hd i
  exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hz)

theorem bounded_tail_iff (y : ℕ → ℝ) :
    BoundedTail y ↔ 0 ≤ y 0 ∧ ∀ j, 0 < j → y j = centered j := by
  refine ⟨fun h => ⟨h.1 0, fun _ hj => determined_positive h hj⟩, ?_⟩
  rintro ⟨h₀,he⟩
  refine ⟨?_, ?_, ?_⟩
  · intro j
    rcases Nat.eq_zero_or_pos j with hj | hj
    · exact hj.symm ▸ h₀
    rw [he j hj]
    exact centered_tail.1 j
  · filter_upwards [eventually_ge_atTop 1] with m hm
    unfold HalfRow
    refine (centered_half_rows m).congr_fun ?_
    intro j
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst j
      rw [Nat.choose_eq_zero_of_lt (by omega : 2*0+2 < 2*m+1)]
      simp
    rw [he j hj]
  · obtain ⟨C,hC⟩ := centered_direct_bound
    let a := directRow y 0 - directRow centered 0
    refine ⟨C + ‖a‖, ?_⟩
    intro k
    change ‖delta (directRow y) k‖ ≤ _
    have ht : delta (directRow y) k = delta (directRow centered) k + a := by
      have hs (i : ℕ) : directRow y (i+1) = directRow centered (i+1) := by
        rw [directRow, directRow, he (i+1) (Nat.succ_pos _)]
      simp only [delta, Finset.sum_range_succ', hs, Nat.choose_zero_right, Nat.cast_one,
        pow_zero, one_mul, a]
      ring
    rw [ht]
    exact (norm_add_le _ _).trans (add_le_add (hC k) le_rfl)

#print axioms finite_delta_bounded
#print axioms determined_positive
#print axioms bounded_tail_iff

end Secondgen.Admission.OddURH

end
