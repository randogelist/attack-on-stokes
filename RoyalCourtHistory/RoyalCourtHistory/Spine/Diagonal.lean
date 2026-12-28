import RoyalCourtHistory.Spine.Fixed

set_option autoImplicit false

namespace RoyalCourtHistory
noncomputable section

private theorem bounded_tests (U : Point) {p : ℕ → ℕ → Prop}
    (h : ∀ i, U.large (p i)) (n : ℕ) :
    U.large (fun k => ∀ i, i < n → p i k) := by
  induction n with
  | zero =>
    exact U.of_forall (fun _ i hi => (Nat.not_lt_zero i hi).elim)
  | succ n ih =>
    refine U.mono (U.both ih (h n)) ?_
    intro k hk i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
    · exact hk.1 i hlt
    · subst i
      exact hk.2

-- A point different from the sum determined by its own tag misses a
-- single test that is large in every target row.
private theorem separate_from_rows (P : Point) (B : ℕ → Point)
    (hne : P ≠ rows (image P fst) B) :
    ∃ E : ℕ → Prop, (∀ j, (B j).large (fun k => E (pack j k))) ∧
      ¬ P.large E := by
  classical
  let R := rows (image P fst) B
  have hex : ∃ p : ℕ → Prop, R.large p ∧ ¬ P.large p := by
    by_contra h
    have hsub : ∀ p : ℕ → Prop, R.large p → P.large p := by
      intro p hp
      by_contra hn
      exact h ⟨p, hp, hn⟩
    apply hne
    change P = R
    apply Point.ext
    intro p
    refine ⟨?_, hsub p⟩
    intro hp
    by_contra hn
    exact (P.neg p).mp (hsub _ ((R.neg p).mpr hn)) hp
  obtain ⟨p, hp, hn⟩ := hex
  let good (j : ℕ) := (B j).large (fun k => p (pack j k))
  have hg : P.large (fun n => good (fst n)) := hp
  refine ⟨fun n => good (fst n) → p n, ?_, ?_⟩
  · intro j
    simp only [fst_pack]
    by_cases hj : good j
    · exact (B j).mono (p := fun k => p (pack j k)) hj (fun _ hk _ => hk)
    · exact (B j).of_forall (fun _ hgood => (hj hgood).elim)
  · intro he
    exact hn (P.mono (P.both hg he) (fun _ h => h.2 h.1))

-- Intersect only the first j tests in row j. This keeps every target
-- row large and tests every source image whose tag is free.
theorem free_row_diagonal {L M : Point} {A B : ℕ → Point} {f : ℕ → ℕ}
    (h : Push (rows L A) f (rows M B)) :
    L.large (fun i =>
      Free (image (A i) (fun k => fst (f (pack i k)))) →
      image (A i) (fun k => f (pack i k)) =
        rows (image (A i) (fun k => fst (f (pack i k)))) B) := by
  classical
  let P (i : ℕ) := image (A i) (fun k => f (pack i k))
  let Q (i : ℕ) := image (P i) fst
  let R (i : ℕ) := rows (Q i) B
  have hex : ∀ i, ∃ E : ℕ → Prop,
      (∀ j, (B j).large (fun k => E (pack j k))) ∧
      (P i ≠ R i → ¬ (P i).large E) := by
    intro i
    by_cases hi : P i = R i
    · exact ⟨fun _ => True, fun j => (B j).all, fun hn => (hn hi).elim⟩
    · obtain ⟨E, hE, hmiss⟩ := separate_from_rows (P i) B hi
      exact ⟨E, hE, fun _ => hmiss⟩
  let E (i : ℕ) := Classical.choose (hex i)
  have hE (i j : ℕ) : (B j).large (fun k => E i (pack j k)) :=
    (Classical.choose_spec (hex i)).1 j
  have hmiss (i : ℕ) : P i ≠ R i → ¬ (P i).large (E i) :=
    (Classical.choose_spec (hex i)).2
  let D (n : ℕ) := ∀ i, i < fst n → E i n
  have ht : (rows M B).large D := by
    change M.large (fun j => (B j).large (fun k => D (pack j k)))
    refine M.of_forall ?_
    intro j
    simpa only [D, fst_pack] using
      bounded_tests (B j) (p := fun i k => E i (pack j k)) (fun i => hE i j) j
  have hs : L.large (fun i => (P i).large D) := (h D).mp ht
  change L.large (fun i => Free (Q i) → P i = R i)
  refine L.mono hs ?_
  intro i hi hfree
  by_contra hne
  apply hmiss i hne
  have htag : (P i).large (fun n => i < fst n) := hfree i
  exact (P i).mono ((P i).both hi htag) (fun _ hn => hn.1 i hn.2)

theorem rk_right_cancel {U V B : Point}
    (h : RK (tensor U B) (tensor V B)) : RK U V := by
  classical
  obtain ⟨f, hf⟩ := h
  have hrows : Push (rows V (fun _ => B)) f (rows U (fun _ => B)) := hf
  have hd := free_row_diagonal hrows
  let q (i k : ℕ) := fst (f (pack i k))
  have hfixed : V.large (fun i => ∃ n, B.large (fun k => q i k = n)) := by
    refine V.mono hd ?_
    intro i hi
    rcases free_or_fixed (image B (q i)) with hfree | hconst
    · have he : image B (fun k => f (pack i k)) =
          tensor (image B (q i)) B := hi hfree
      have hp : Push B (fun k => f (pack i k)) (tensor (image B (q i)) B) := by
        rw [← he]
        intro p
        rfl
      exact (tensor_not_right hfree B ⟨_, hp⟩).elim
    · exact hconst
  let g (i : ℕ) :=
    if hi : ∃ n, B.large (fun k => q i k = n) then Classical.choose hi else 0
  have he : (rows V (fun _ => B)).large (fun n => fst (f n) = g (fst n)) := by
    change V.large (fun i => B.large (fun k => fst (f (pack i k)) = g (fst (pack i k))))
    refine V.mono hfixed ?_
    intro i hi
    have hgi : B.large (fun k => q i k = g i) := by
      dsimp only [g]
      rw [dif_pos hi]
      exact Classical.choose_spec hi
    simpa only [q, fst_pack] using hgi
  have hk : Push (rows V (fun _ => B)) (fun n => g (fst n)) U :=
    (hrows.trans (rows_fst U (fun _ => B))).congr he
  refine ⟨g, ?_⟩
  intro p
  exact (hk p).trans ((rows_fst V (fun _ => B)) (fun i => p (g i))).symm

end
end RoyalCourtHistory
