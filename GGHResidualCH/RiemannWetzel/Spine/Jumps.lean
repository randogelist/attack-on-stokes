import RiemannWetzel.Spine.Definitions

/-!
BX15–16. Actual upper bands and their half-open intervals of constancy.
The latest reference ordinate below a deficit is itself a deficit point.
This avoids introducing an ordering of the combined two divisors.
-/

noncomputable section

open Set
namespace RiemannWetzel
set_option autoImplicit false

variable {f : Fn} {U : Set ℝ}

theorem upperBand_mono (f : Fn) : Monotone (upperBand f) := by
  intro t s h z hz
  exact ⟨hz.1, hz.2.1, hz.2.2.trans h⟩

private theorem count_of_same_band {t s : ℝ} (h : upperBand f t = upperBand f s) :
    count f t = count f s := by
  classical
  unfold count
  rw [h]

theorem FiniteBands.monotone_count (hf : FiniteBands f) : Monotone (count f) := by
  classical
  intro t s h
  unfold count
  rw [dif_pos (hf t), dif_pos (hf s)]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro z hz
    exact (hf s).mem_toFinset.mpr (upperBand_mono f h ((hf t).mem_toFinset.mp hz))
  · exact fun _ _ _ => Nat.zero_le _

/-- Only zeros in the fixed bounded band up to t + 1 matter. Choose the
least ordinate strictly greater than t there, or use t + 1 if none exists. -/
theorem FiniteBands.count_right (hf : FiniteBands f) (t : ℝ) :
    ∃ u : ℝ, t < u ∧ ∀ x ∈ Ico t u, count f x = count f t := by
  let S : Set ℂ := {z | z ∈ upperBand f (t + 1) ∧ t < z.im}
  have hfin : S.Finite := (hf (t + 1)).subset (fun _ hz => hz.1)
  have cut : ∃ u : ℝ, t < u ∧ u ≤ t + 1 ∧ ∀ z ∈ S, u ≤ z.im := by
    rcases S.eq_empty_or_nonempty with hempty | hne
    · refine ⟨t + 1, by linarith, le_rfl, ?_⟩
      intro z hz
      exact False.elim (by simpa [hempty] using hz)
    · obtain ⟨a, ha, hmin⟩ := Set.exists_min_image S Complex.im hfin hne
      exact ⟨a.im, ha.2, ha.1.2.2, hmin⟩
  obtain ⟨u, htu, hu, hcut⟩ := cut
  refine ⟨u, htu, ?_⟩
  intro x hx
  apply count_of_same_band
  refine Set.Subset.antisymm ?_ (upperBand_mono f hx.1)
  intro z hz
  refine ⟨hz.1, hz.2.1, le_of_not_gt ?_⟩
  intro hgt
  have hzS : z ∈ S := ⟨upperBand_mono f (hx.2.le.trans hu) hz, hgt⟩
  exact (not_lt_of_ge (hcut z hzS)) (hz.2.2.trans_lt hx.2)

/-- A deficit at a positive height persists on a right interval. Only
the count for f must be locally constant since the reference can increase. -/
theorem deficit_interval (h : Confined U f) {v : ℝ} (hv : 0 < v)
    (hd : count f v < count xi v) : ∃ u : ℝ, v < u ∧ Ico v u ⊆ U := by
  obtain ⟨u, hu, hconst⟩ := h.1.finite.count_right v
  refine ⟨u, hu, ?_⟩
  intro x hx
  by_contra hout
  have he := h.2 x (hv.trans_le hx.1) hout
  have hle : count xi v ≤ count xi x := xi_finiteBands.monotone_count hx.1
  exact (hd.trans_le hle).ne ((hconst x hx).symm.trans he)

/-- Choose the last reference height at or below s. The corresponding
upper band for ξ already contains every zero counted at s. -/
theorem deficit_height (h : Confined U f) {s : ℝ} (hs : count f s < count xi s) :
    ∃ v ∈ J U, v ≤ s ∧ count xi v = count xi s ∧ count f v < count xi v := by
  classical
  have hne : (upperBand xi s).Nonempty := by
    by_contra hn
    have hempty : upperBand xi s = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    have hfin : (xi_finiteBands s).toFinset = ∅ :=
      Set.Finite.toFinset_eq_empty.mpr hempty
    have hz : count xi s = 0 := by
      unfold count
      rw [dif_pos (xi_finiteBands s), hfin, Finset.sum_empty]
    rw [hz] at hs
    exact Nat.not_lt_zero _ hs
  obtain ⟨z, hz, hmax⟩ :=
    Set.exists_max_image (upperBand xi s) Complex.im (xi_finiteBands s) hne
  have hev : count xi z.im = count xi s := by
    apply count_of_same_band
    refine Set.Subset.antisymm (upperBand_mono xi hz.2.2) ?_
    intro w hw
    exact ⟨hw.1, hw.2.1, hmax w hw⟩
  have hd : count f z.im < count xi z.im := by
    rw [hev]
    exact (h.1.finite.monotone_count hz.2.2).trans_lt hs
  have hheight : Height z.im := ⟨hz.2.1, z, hz.1, rfl⟩
  exact ⟨z.im, ⟨hheight, deficit_interval h hz.2.1 hd⟩, hz.2.2, hev, hd⟩

/-- BX15. A deficit after an exact sample requires a permitted height
strictly after that sample. The preceding lemma also bounds it above by s. -/
theorem find_window {f : Fn} {U : Set ℝ} (h : Confined U f) {t s : ℝ}
    (ht : 0 < t) (hts : t < s) (he : count f t = count xi t)
    (hs : count f s < count xi s) : ∃ v ∈ J U, t < v := by
  obtain ⟨v, hv, _, href, _⟩ := deficit_height h hs
  refine ⟨v, hv, lt_of_not_ge ?_⟩
  intro hvt
  have hle : count xi s ≤ count f s := calc
    count xi s = count xi v := href.symm
    _ ≤ count xi t := xi_finiteBands.monotone_count hvt
    _ = count f t := he.symm
    _ ≤ count f s := h.1.finite.monotone_count hts.le
  exact (not_lt_of_ge hle) hs

theorem exact_of_no_windows (h : Confined U f) (hj : J U = ∅) : Exact f := by
  refine ⟨h.1, ?_⟩
  intro t ht
  apply le_antisymm (h.1.discrepancy t ht).1
  apply le_of_not_gt
  intro hd
  obtain ⟨v, hv, _⟩ := deficit_height h hd
  simpa [hj] using hv

/-- Once a permitted height can no longer occur, equality persists. -/
theorem exact_after_bound (h : Confined U f) {t : ℝ} (ht : 0 < t)
    (hbound : ∀ v ∈ J U, v ≤ t) (he : count f t = count xi t) :
    ∀ s ≥ t, count f s = count xi s := by
  intro s hts
  rcases hts.eq_or_lt with heq | hlt
  · exact heq ▸ he
  apply le_antisymm (h.1.discrepancy s (ht.trans hlt)).1
  apply le_of_not_gt
  intro hs
  obtain ⟨v, hv, hgt⟩ := find_window h ht hlt he hs
  exact (not_lt_of_ge (hbound v hv)) hgt

/-- The constant offset is allowed to be one. No eventual equality of the
two counting functions is asserted in that case. -/
theorem tail_offset_of_finite_windows (h : Confined U f) (hj : (J U).Finite) :
    ∃ T : ℝ, 0 < T ∧ ∃ c : ℕ, c ≤ 1 ∧ ∀ s ≥ T, count xi s = count f s + c := by
  obtain ⟨m, hm⟩ := Set.exists_upper_bound_image (J U) (fun x => x) hj
  let a := max m 1
  have ha : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  by_cases hit : ∃ t ≥ a, count f t = count xi t
  · obtain ⟨t, hta, he⟩ := hit
    have ht := ha.trans_le hta
    have hb : ∀ v ∈ J U, v ≤ t := fun v hv =>
      (hm v hv).trans ((le_max_left m 1).trans hta)
    refine ⟨t, ht, 0, Nat.zero_le _, ?_⟩
    intro s hs
    exact (exact_after_bound h ht hb he s hs).symm
  · refine ⟨a, ha, 1, le_rfl, ?_⟩
    intro s hs
    have hne : count f s ≠ count xi s := fun he => hit ⟨s, hs, he⟩
    have hdis := h.1.discrepancy s (ha.trans_le hs)
    exact le_antisymm hdis.2 (Nat.succ_le_of_lt (lt_of_le_of_ne hdis.1 hne))

/-- BX16. Only a sample in every positive open interval is needed. -/
theorem exact_of_interval_samples (h : Admissible f)
    (sample : ∀ t u : ℝ, 0 < t → t < u →
      ∃ x ∈ Ioo t u, count f x = count xi x) : Exact f := by
  refine ⟨h, ?_⟩
  intro t ht
  obtain ⟨u, hu, hfu⟩ := h.finite.count_right t
  obtain ⟨v, hv, hxv⟩ := xi_finiteBands.count_right t
  obtain ⟨x, ⟨htx, hxu⟩, he⟩ := sample t (min u v) ht (lt_min hu hv)
  have hux : x ∈ Ico t u := ⟨htx.le, hxu.trans_le (min_le_left _ _)⟩
  have hvx : x ∈ Ico t v := ⟨htx.le, hxu.trans_le (min_le_right _ _)⟩
  exact (hfu x hux).symm.trans (he.trans (hxv x hvx))

theorem exact_of_dense_counts (h : Admissible f) {S : Set ℝ} (hd : Dense S)
    (hs : ∀ x ∈ S, 0 < x → count f x = count xi x) : Exact f := by
  apply exact_of_interval_samples h
  intro t u ht htu
  obtain ⟨x, hx, htx, hxu⟩ := hd.exists_between htu
  exact ⟨x, ⟨htx, hxu⟩, hs x hx (ht.trans htx)⟩

end RiemannWetzel
end
