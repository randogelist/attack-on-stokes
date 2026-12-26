import TheEndOfRH.GL2LitSymAnchor.Spine.IdealCount

/-!
Positive ideal density implies unbounded finite reciprocal sums.
After deleting any previously chosen finite set we can still collect
a fixed positive mass by going far enough out in the norm cutoff.
-/

set_option autoImplicit false
noncomputable section

namespace R07GL2.LitSym.IdealCount

open GrandRHGL12.Arithmetic Filter
open scoped NumberField Classical BigOperators Topology

universe u
variable {K : Type u} [Field K] [NumberField K]

/-- At a sufficiently large cutoff Y the full count exceeds 3cY/4,
while the old finite set has fewer than cY/4 elements. -/
theorem fresh_mass (S : Finset (PrimePlace K)) {c : ℝ} (hc : 0 < c)
    (hd : Tendsto (fun x : ℝ => ((bag S x).card : ℝ) / x) atTop (𝓝 c))
    (B : Finset (Integral K)) :
    ∃ T : Finset (Integral K), Disjoint B T ∧
      (∀ I ∈ T, ∀ v ∈ S, ¬ v.asIdeal ∣ I.val) ∧
      c/2 < ∑ I ∈ T, 1 / (Ideal.absNorm I.val : ℝ) := by
  have hcount : ∀ᶠ Y : ℝ in atTop, 3*c/4 < ((bag S Y).card : ℝ) / Y :=
    hd.eventually (lt_mem_nhds (by linarith only [hc] : 3*c/4 < c))
  obtain ⟨Y, hY, hB, hbag⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((eventually_gt_atTop ((B.card : ℝ) / (c/4))).and hcount)).exists
  let T := bag S Y \ B
  have hcard : ((bag S Y).card : ℝ) ≤ (T.card : ℝ) + (B.card : ℝ) := by
    exact_mod_cast (show (bag S Y).card ≤ T.card + B.card from
      Finset.card_le_card_sdiff_add_card)
  have hold := (div_lt_iff₀ (by positivity : 0 < c/4)).mp hB
  have hfull := (lt_div_iff₀ hY).mp hbag
  have hmass : c/2 < (T.card : ℝ) * (1 / Y) := by
    rw [← mul_div_assoc, mul_one]
    apply (lt_div_iff₀ hY).mpr
    nlinarith only [hcard, hold, hfull]
  have hmem : ∀ I ∈ T, I ∈ bag S Y :=
    fun _ hI => (Finset.mem_sdiff.mp hI).1
  refine ⟨T, ?_, ?_, ?_⟩
  · exact Finset.disjoint_left.mpr fun _ hB' hT => (Finset.mem_sdiff.mp hT).2 hB'
  · intro I hI
    exact ((mem_bag S Y I).mp (hmem I hI)).2
  · calc
      c/2 < (T.card : ℝ) * (1 / Y) := hmass
      _ = ∑ _I ∈ T, (1 : ℝ) / Y := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        refine Finset.sum_le_sum ?_
        intro I hI
        exact div_le_div_of_nonneg_left zero_le_one (norm_positive I)
          ((mem_bag S Y I).mp (hmem I hI)).1

/-- The excluded prime set stays fixed for all finite sums. -/
theorem reciprocal_unbounded (S : Finset (PrimePlace K)) (A : ℝ) :
    ∃ B : Finset (Integral K),
      (∀ I ∈ B, ∀ v ∈ S, ¬ v.asIdeal ∣ I.val) ∧
      A < ∑ I ∈ B, 1 / (Ideal.absNorm I.val : ℝ) := by
  obtain ⟨c, hc, hd⟩ := density S
  have batches (n : ℕ) : ∃ B : Finset (Integral K),
      (∀ I ∈ B, ∀ v ∈ S, ¬ v.asIdeal ∣ I.val) ∧
      (n : ℝ) * (c/2) ≤ ∑ I ∈ B, 1 / (Ideal.absNorm I.val : ℝ) := by
    induction n with
    | zero => exact ⟨∅, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨B, hB, hb⟩ := ih
      obtain ⟨T, hdj, hT, ht⟩ := fresh_mass S hc hd B
      refine ⟨B ∪ T, ?_, ?_⟩
      · intro I hI
        rcases Finset.mem_union.mp hI with h | h
        · exact hB I h
        · exact hT I h
      · rw [Finset.sum_union hdj, Nat.cast_succ, add_mul, one_mul]
        exact add_le_add hb ht.le
  obtain ⟨n, hn⟩ := exists_nat_gt (A / (c/2))
  obtain ⟨B, hB, hb⟩ := batches n
  exact ⟨B, hB, ((div_lt_iff₀ (by positivity : 0 < c/2)).mp hn).trans_le hb⟩

end R07GL2.LitSym.IdealCount
end
