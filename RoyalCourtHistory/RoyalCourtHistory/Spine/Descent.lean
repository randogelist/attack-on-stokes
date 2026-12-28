import RoyalCourtHistory.Spine.Embedding

/-! BX96. Any reduction of the three-coordinate presentations induces a
unique map of the first two labels up to equality on a large set. -/
set_option autoImplicit false
namespace RoyalCourtHistory
noncomputable section

def flat (L : Point) (A B : ℕ → Point) : Point :=
  rows (rows L A) (fun i => B (fst i))

def reassoc (n : ℕ) : ℕ := pack (pack (fst n) (fst (snd n))) (snd (snd n))

theorem flat_push (L : Point) (A B : ℕ → Point) :
    Push (rows L (fun n => tensor (A n) (B n))) reassoc (flat L A B) := by
  intro p
  change L.large (fun n => (A n).large (fun k => (B (fst (pack n k))).large
    (fun z => p (pack (pack n k) z)))) ↔
    L.large (fun n => (A n).large (fun k => (B n).large
      (fun z => p (reassoc (pack n (pack k z))))))
  simp only [reassoc, fst_pack, snd_pack]

theorem flat_rep {p : Set Orbit} (b : Ladder p) (L : Point) (a : ℕ → Orbit) :
    cls (flat L (fun i => rep (a i)) (fun i => rep (b.d i))) = seqLift b L a := by
  let A (i : ℕ) := rep (a i)
  let B (i : ℕ) := rep (b.d i)
  let R (i : ℕ) := tensor (A i) (B i)
  have he : cls (flat L A B) = cls (rows L R) := by
    refine cls_eq.mpr ⟨⟨reassoc,flat_push L A B⟩,?_⟩
    refine ⟨fun z => pack (fst (fst z)) (pack (snd (fst z)) (snd z)), ?_⟩
    intro q
    change L.large (fun n => (A n).large (fun k => (B n).large
      (fun z => q (pack n (pack k z))))) ↔
      L.large (fun n => (A n).large (fun k => (B (fst (pack n k))).large
        (fun z => q (pack (fst (fst (pack (pack n k) z)))
          (pack (snd (fst (pack (pack n k) z))) (snd (pack (pack n k) z)))))))
    simp only [fst_pack, snd_pack]
  exact he.trans (sum_cls L R).symm

variable {L M : Point} {A B C : ℕ → Point} {f : ℕ → ℕ}

private theorem first_not_smaller {D : ℕ → Point} (h : Push (rows L D) f M)
    (hc : L = M ∨ ¬ RK M L) :
    (rows L D).large (fun n => fst n ≤ f n) := by
  by_contra hn
  let F (z : ℕ) := pack (f z) 0
  have hb : (rows L D).large (fun z => fst (F z) ≤ fst z) := by
    simp only [F, fst_pack]
    exact (rows L D).mono (((rows L D).neg _).mpr hn) (fun _ hz => (lt_of_not_ge hz).le)
  obtain ⟨s,hs⟩ := bounded_tag hb
  have he : (rows L D).large (fun z => f z = s (fst z)) := by
    simpa only [Tagged, F, fst_pack] using hs
  have hpush : Push L s M := by
    intro q
    exact ((h.congr (g := fun z => s (fst z)) he) q).trans
      ((rows_fst L D) (fun i => q (s i))).symm
  have e : L = M := hc.resolve_right (fun k => k ⟨s,hpush⟩)
  subst M
  have hi := ((rows_fst L D) (fun i => s i = i)).mp (fixed_ae hpush)
  exact hn ((rows L D).mono ((rows L D).both he hi)
    (fun _ a => (a.1.trans a.2).symm.le))

private theorem first_bounds (hf : Push (flat L A B) f (flat M C B))
    (hc : L = M ∨ ¬ RK M L) :
    (rows L A).large (fun i => (Tag (fun j => B (fst j)) f i).large
      (fun j => fst i ≤ fst j)) := by
  have ht := ((flat_push L A B).trans hf).trans
    ((rows_fst (rows M C) (fun j => B (fst j))).trans (rows_fst M C))
  have hs := first_not_smaller ht hc
  have hfst (z : ℕ) : fst (fst (reassoc z)) = fst z := by
    simp only [reassoc, fst_pack]
  have hw : (flat L A B).large (fun z => fst (fst z) ≤ fst (fst (f z))) := by
    apply ((flat_push L A B) _).mpr
    simp only [hfst]
    exact hs
  change (rows L A).large (fun i => (B (fst i)).large
    (fun z => fst (fst (pack i z)) ≤ fst (fst (f (pack i z))))) at hw
  simp only [fst_pack] at hw
  exact hw

private theorem index_principal {D : Point} {i : ℕ}
    (hb : StrictMono (fun n => cls (B n)))
    (hge : D.large (fun j => fst i ≤ fst j))
    (hfree : Free D → RK (rows D (fun j => B (fst j))) (B (fst i))) :
    ∃ k, D.large (fun j => j = k) := by
  rcases free_or_fixed D with hd | he
  · have hh := hfree hd
    by_cases h : D.large (fun j => fst j = fst i)
    · have hrow : RK (tensor D (B (fst i))) (rows D (fun j => B (fst j))) := by
        apply rows_mono (A := fun _ => B (fst i))
        refine D.mono h ?_
        intro j hj
        rw [hj]
        exact RK.refl _
      exact (tensor_not_right hd (B (fst i)) (hrow.trans hh)).elim
    · have hn : D.large (fun j => fst i < fst j) :=
        D.mono (D.both hge ((D.neg _).mpr h))
          (fun _ a => lt_of_le_of_ne a.1 (Ne.symm a.2))
      have hrow : RK (B (fst i + 1)) (rows D (fun j => B (fst j))) := by
        apply rows_lower
        exact D.mono hn (fun _ hj => cls_le.mp (hb.monotone (Nat.succ_le_of_lt hj)))
      exact ((not_le_of_gt (hb (Nat.lt_succ_self (fst i)))) (cls_le.mpr (hrow.trans hh))).elim
  · exact he

theorem label_descent (hb : StrictMono (fun n => cls (B n)))
    (hc : L = M ∨ ¬ RK M L) (hf : Push (flat L A B) f (flat M C B)) :
    ∃ s, Push (rows L A) s (rows M C) ∧
      (flat L A B).large (fun z => fst (f z) = s (fst z)) ∧
      ∀ t : ℕ → ℕ, (flat L A B).large (fun z => fst (f z) = t (fst z)) →
        (rows L A).large (fun i => s i = t i) := by
  let Z (i : ℕ) := B (fst i)
  have hf' : Push (rows (rows L A) Z) f (rows (rows M C) Z) := hf
  have hd : (rows L A).large (fun i => Free (Tag Z f i) →
      RowImage Z f i = rows (Tag Z f i) Z) := free_row_diagonal hf'
  have he : (rows L A).large (fun i => ∃ k, (Tag Z f i).large (fun j => j = k)) := by
    refine (rows L A).mono ((rows L A).both (first_bounds hf hc) hd) ?_
    intro i hi
    apply index_principal (i := i) hb hi.1
    intro ha
    change RK (rows (Tag Z f i) Z) (Z i)
    rw [← hi.2 ha]
    exact ⟨_,push_image (Z i) (fun k => f (pack i k))⟩
  obtain ⟨s,hs⟩ := (rows L A).choose_ae
    (r := fun i k => (Tag Z f i).large (fun j => j = k)) he
  have ht : Tagged (rows L A) Z f s := tagged_iff.mpr hs
  refine ⟨s,tag_push hf' ht,ht,?_⟩
  intro t h
  apply ((rows_fst (rows L A) Z) (fun i => s i = t i)).mpr
  exact (flat L A B).mono ((flat L A B).both ht h) (fun _ a => a.1.symm.trans a.2)

end
end RoyalCourtHistory
