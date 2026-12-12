import Spine.Defs

noncomputable section
open scoped Classical

namespace OddZetaTwoThirds

/-- A single positive denominator clears every integral linear form on a
finite family of rational values, including the integer constant term. -/
private theorem common_denominator {x : ℕ → ℝ} {S : Finset ℕ}
    (h : ∀ k ∈ S, ¬ Irrational (x k)) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ (c : ℤ) (b : ℕ → ℤ), ∃ z : ℤ,
      (Q : ℝ) * ((c : ℝ) + ∑ k ∈ S, (b k : ℝ) * x k) = (z : ℝ) := by
  revert h
  induction S using Finset.induction_on with
  | empty =>
      intro _
      exact ⟨1, Nat.one_pos, fun c _ => ⟨c, by simp⟩⟩
  | insert a S ha ih =>
      intro h
      obtain ⟨Q, hQ, hforms⟩ := ih (fun k hk => h k (Finset.mem_insert_of_mem hk))
      obtain ⟨q, hq⟩ := exists_rat_of_not_irrational (h a (Finset.mem_insert_self _ _))
      have hden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
      have haq : (q.den : ℝ) * x a = (q.num : ℝ) := by
        rw [hq, Rat.cast_def, mul_comm, div_mul_cancel₀ _ hden]
      refine ⟨Q * q.den, Nat.mul_pos hQ q.den_pos, ?_⟩
      intro c b
      obtain ⟨z, hz⟩ := hforms c b
      refine ⟨(q.den : ℤ) * z + (Q : ℤ) * b a * q.num, ?_⟩
      simp only [Finset.sum_insert ha, Nat.cast_mul, Int.cast_add, Int.cast_mul,
        Int.cast_natCast]
      rw [← hz, ← haq]
      ring

/-- If every deletion of at most `r / 4` indices leaves arbitrarily small
nonzero integral linear forms, then more than `r / 4` values are irrational. -/
theorem count_of_smallForm {x : ℕ → ℝ} {N r : ℕ}
    (h : ∀ I : Finset ℕ, I ⊆ Finset.Icc 1 N → 4 * I.card ≤ r →
      ∀ Q : ℕ, 0 < Q → SmallForm x (Finset.Icc 1 N \ I) Q) :
    r < 4 * count x N := by
  apply lt_of_not_ge
  intro hsmall
  let I := (Finset.Icc 1 N).filter (fun k => Irrational (x k))
  have hI : I ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
  change 4 * I.card ≤ r at hsmall
  have hrat : ∀ k ∈ Finset.Icc 1 N \ I, ¬ Irrational (x k) := by
    intro k hk hirr
    obtain ⟨hkN, hkI⟩ := Finset.mem_sdiff.mp hk
    exact hkI (Finset.mem_filter.mpr ⟨hkN, hirr⟩)
  obtain ⟨Q, hQ, hforms⟩ := common_denominator hrat
  obtain ⟨c, b, hpos, hlt⟩ := h I hI hsmall Q hQ
  obtain ⟨z, hz⟩ := hforms c b
  have hQr : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hmul := mul_pos hQr hpos
  have habs : (Q : ℝ) * |(c : ℝ) + ∑ k ∈ Finset.Icc 1 N \ I, (b k : ℝ) * x k| =
      (↑|z| : ℝ) := by
    rw [Int.cast_abs, ← hz, abs_mul, abs_of_nonneg hQr.le]
  rw [habs] at hmul hlt
  have hzi : (0 : ℤ) < |z| := by exact_mod_cast hmul
  have hzi' : (1 : ℤ) ≤ |z| := by omega
  have hone : (1 : ℝ) ≤ (↑|z| : ℝ) := by exact_mod_cast hzi'
  exact (not_le_of_gt hlt) hone

end OddZetaTwoThirds

end
