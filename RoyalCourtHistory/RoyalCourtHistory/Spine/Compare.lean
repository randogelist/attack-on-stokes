import RoyalCourtHistory.Spine.Classes

/-! Disjoint presentations, the weak P dichotomy and the two comparison cases. -/
set_option autoImplicit false
namespace RoyalCourtHistory
noncomputable section

/-- Each countable family of other free points misses a clopen neighborhood. -/
structure WeakP (M : Point) : Prop where
  free : Free M
  sep : ∀ D : ℕ → Point, ∃ p, M.large p ∧
    ∀ i, Free (D i) → D i ≠ M → ¬ (D i).large p

def Tagged (L : Point) (A : ℕ → Point) (f h : ℕ → ℕ) : Prop :=
  (rows L A).large (fun z => fst (f z) = h (fst z))

def Tag (A : ℕ → Point) (f : ℕ → ℕ) (i : ℕ) : Point :=
  image (A i) (fun k => fst (f (pack i k)))

def RowImage (A : ℕ → Point) (f : ℕ → ℕ) (i : ℕ) : Point :=
  image (A i) (fun k => f (pack i k))

variable {L M : Point} {A B : ℕ → Point} {f g h : ℕ → ℕ}

theorem tagged_iff : Tagged L A f h ↔
    L.large (fun i => (A i).large (fun k => fst (f (pack i k)) = h i)) := by
  unfold Tagged
  change L.large (fun i => (A i).large (fun k =>
    fst (f (pack i k)) = h (fst (pack i k)))) ↔ _
  simp only [fst_pack]

theorem tag_push (hf : Push (rows L A) f (rows M B)) (ht : Tagged L A f h) :
    Push L h M := by
  have hh : Push (rows L A) (fun z => h (fst z)) M :=
    (hf.trans (rows_fst M B)).congr ht
  intro p
  exact (hh p).trans ((rows_fst L A) (fun i => p (h i))).symm

theorem weak_cases (hm : WeakP M) (hf : Push (rows L A) f (rows M B)) :
    (∃ h, Tagged L A f h) ∨ L.large (fun i => RowImage A f i = rows M B) := by
  classical
  by_cases hp : L.large (fun i => ∃ j, (A i).large (fun k => fst (f (pack i k)) = j))
  · obtain ⟨s,hs⟩ := L.choose_ae (r := fun i j =>
      (A i).large (fun k => fst (f (pack i k)) = j)) hp
    exact Or.inl ⟨s,tagged_iff.mpr hs⟩
  right
  have hfree : L.large (fun i => Free (Tag A f i)) := by
    refine L.mono ((L.neg _).mpr hp) ?_
    intro i hi
    exact (free_or_fixed (Tag A f i)).resolve_right hi
  obtain ⟨p,hp',hsep⟩ := hm.sep (Tag A f)
  have he : L.large (fun i => (Tag A f i).large p) :=
    ((hf.trans (rows_fst M B)) p).mp hp'
  have hd : L.large (fun i => Free (Tag A f i) →
      RowImage A f i = rows (Tag A f i) B) := free_row_diagonal hf
  refine L.mono (L.both hd (L.both hfree he)) ?_
  intro i hi
  have htag : Tag A f i = M := by
    by_contra hn
    exact hsep i hi.2.1 hn hi.2.2
  exact (hi.1 hi.2.1).trans (congrArg (fun D => rows D B) htag)

theorem Point.test_of_ne {U V : Point} (h : U ≠ V) :
    ∃ p, U.large p ∧ ¬ V.large p := by
  classical
  by_contra hn
  have sub : ∀ p, U.large p → V.large p := by
    intro p hp
    by_contra hv
    exact hn ⟨p,hp,hv⟩
  apply h
  apply Point.ext
  intro p
  refine ⟨sub p, ?_⟩
  intro hv
  by_contra hu
  exact (V.neg p).mp (sub _ ((U.neg p).mpr hu)) hv

/-- Independent tests at each row determine the row points almost everywhere. -/
theorem tests_ext {P Q : ℕ → Point}
    (ht : ∀ E : ℕ → ℕ → Prop,
      L.large (fun i => (P i).large (E i)) ↔ L.large (fun i => (Q i).large (E i))) :
    L.large (fun i => P i = Q i) := by
  classical
  by_contra hn
  have he := L.mono ((L.neg _).mpr hn) (fun _ hi => Point.test_of_ne hi)
  obtain ⟨E,hE⟩ := L.choose_ae (r := fun i p => (P i).large p ∧ ¬ (Q i).large p) he
  have hp := (ht E).mp (L.mono hE (fun _ hi => hi.1))
  obtain ⟨_,hi,hq⟩ := L.witness (L.both hE hp)
  exact hi.2 hq

theorem same_tag_rows (hf : Push (rows L A) f (rows L B)) (ht : Tagged L A f id) :
    L.large (fun i => RK (B i) (A i)) := by
  let R (i : ℕ) := image (A i) (fun k => snd (f (pack i k)))
  have he : L.large (fun i => B i = R i) := by
    apply tests_ext
    intro E
    let p (z : ℕ) := E (fst z) (snd z)
    have h1 : (rows L B).large p ↔ L.large (fun i => (B i).large (E i)) := by
      change L.large (fun i => (B i).large (fun k => p (pack i k))) ↔ _
      simp only [p, fst_pack, snd_pack]
    refine (h1.symm.trans (hf p)).trans ?_
    change L.large (fun i => (A i).large (fun k => p (f (pack i k)))) ↔ _
    apply L.congr
    refine L.mono (tagged_iff.mp ht) ?_
    intro i hi
    change (A i).large (fun k => E (fst (f (pack i k))) (snd (f (pack i k)))) ↔
      (A i).large (fun k => E i (snd (f (pack i k))))
    exact (A i).congr ((A i).mono hi (fun k hk => by rw [hk] <;> rfl))
  refine L.mono he ?_
  intro i hi
  rw [hi]
  exact ⟨_,push_image (A i) (fun k => snd (f (pack i k)))⟩

theorem compare_rows (hm : WeakP M) (hf : Push (rows L A) f (rows M B))
    (hLM : L = M ∨ ¬ RK M L) :
    (L = M ∧ L.large (fun i => RK (B i) (A i))) ∨
      L.large (fun i => RK (rows M B) (A i)) := by
  rcases weak_cases hm hf with ⟨s,hs⟩ | he
  · have hs' := tag_push hf hs
    have e : L = M := hLM.resolve_right (fun hn => hn ⟨s,hs'⟩)
    subst M
    have hi := fixed_ae hs'
    have ht : Tagged L A f id := by
      apply tagged_iff.mpr
      refine L.mono (L.both (tagged_iff.mp hs) hi) ?_
      intro i h
      exact (A i).mono h.1 (fun _ a => a.trans h.2)
    exact Or.inl ⟨rfl,same_tag_rows hf ht⟩
  · right
    refine L.mono he ?_
    intro i hi
    rw [← hi]
    exact ⟨_,push_image (A i) (fun k => f (pack i k))⟩

theorem compare_sum {a b : ℕ → Orbit} (hm : WeakP M)
    (hLM : L = M ∨ ¬ RK M L) :
    sumType M b ≤ sumType L a ↔
      (L = M ∧ L.large (fun i => b i ≤ a i)) ∨
      L.large (fun i => sumType M b ≤ a i) := by
  constructor
  · intro h
    change RK (rows M (fun i => rep (b i))) (rows L (fun i => rep (a i))) at h
    obtain ⟨f,hf⟩ := h
    rcases compare_rows (A := fun i => rep (a i)) (B := fun i => rep (b i))
        hm hf hLM with ⟨e,he⟩ | he
    · exact Or.inl ⟨e,L.mono he (fun _ hi => rep_le.mpr hi)⟩
    · right
      refine L.mono he ?_
      intro i hi
      have hh : sumType M b ≤ cls (rep (a i)) := hi
      rwa [cls_rep] at hh
  · rintro (⟨e,he⟩ | he)
    · subst M
      exact sum_mono he
    · exact sum_lower he

end
end RoyalCourtHistory
