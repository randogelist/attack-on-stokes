import RoyalCourtWOB.Spine.Tower

/-!
Ground-universe construction. Here every subset of ℕ is old.
The inputs concern the indexing order and its enumerations. No operation
selecting pseudointersections or deciding the next set is assumed.
-/

namespace RoyalCourtWOB

set_option autoImplicit false

universe u

/-- Optional entries allow an empty initial segment. Repetitions are harmless. -/
structure InitialListings (ι : Type u) [LinearOrder ι] where
  entry : (i : ι) → ℕ → Option {j : ι // j < i}
  covers : ∀ (i j : ι) (h : j < i), ∃ n, entry i n = some ⟨j, h⟩

namespace GroundDiagonal

def prefixLevel (a : ℕ → Set ℕ) (n : ℕ) : Set ℕ :=
  {k | ∀ m : ℕ, m ≤ n → k ∈ a m}

theorem levels_infinite (a : ℕ → Set ℕ) (inf : ∀ n, (a n).Infinite)
    (comp : ∀ m n, AlmostSubset (a m) (a n) ∨ AlmostSubset (a n) (a m)) :
    ∀ n, (prefixLevel a n).Infinite := by
  have lower : ∀ n, ∃ m, AlmostSubset (a m) (prefixLevel a n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨0, AlmostSubset.of_subset ?_⟩
      intro k hk m hm
      have he : m = 0 := Nat.eq_zero_of_le_zero hm
      subst m
      exact hk
    | succ n ih =>
      obtain ⟨m, hm⟩ := ih
      have sub : prefixLevel a n ∩ a (n + 1) ⊆ prefixLevel a (n + 1) := by
        intro k hk l hl
        rcases lt_or_eq_of_le hl with hlt | he
        · exact hk.1 l (Nat.le_of_lt_succ hlt)
        · subst l
          exact hk.2
      rcases comp m (n + 1) with h | h
      · exact ⟨m, (hm.inter h).trans (AlmostSubset.of_subset sub)⟩
      · exact ⟨n + 1, ((h.trans hm).inter (AlmostSubset.refl (a (n + 1)))).trans
          (AlmostSubset.of_subset sub)⟩
  intro n
  obtain ⟨m, hm⟩ := lower n
  exact hm.infinite (inf m)

def candidate (a : ℕ → Set ℕ) (n k : ℕ) : Prop :=
  n ≤ k ∧ k ∈ prefixLevel a n

theorem candidate_exists {a : ℕ → Set ℕ} (inf : ∀ n, (prefixLevel a n).Infinite)
    (n : ℕ) : ∃ k, candidate a n k := by
  rcases Classical.em (∃ k, candidate a n k) with h | h
  · exact h
  · exfalso
    apply inf n
    apply (Set.finite_Iio n).subset
    intro k hk
    exact lt_of_not_ge (fun hnk => h ⟨k, hnk, hk⟩)

theorem least_nat (p : ℕ → Prop) (h : ∃ n, p n) :
    ∃ k, p k ∧ ∀ l, p l → k ≤ l := by
  have aux : ∀ n : ℕ, (∃ i, i ≤ n ∧ p i) → ∃ k, p k ∧ ∀ l, p l → k ≤ l := by
    intro n
    induction n with
    | zero =>
      rintro ⟨k, hk, hp⟩
      exact ⟨k, hp, fun l _ => le_trans hk (Nat.zero_le l)⟩
    | succ n ih =>
      rintro ⟨k, hk, hp⟩
      rcases Classical.em (∃ l, l ≤ n ∧ p l) with hex | hno
      · exact ih hex
      · refine ⟨k, hp, ?_⟩
        intro l hl
        have hlt : n < l := lt_of_not_ge (fun hle => hno ⟨l, hle, hl⟩)
        exact le_trans hk (Nat.succ_le_of_lt hlt)
  obtain ⟨n, hn⟩ := h
  exact aux n ⟨n, le_rfl, hn⟩

/-- Collect the least candidates by separation. The definition makes sense
even for a sequence with an empty level. -/
def diagonal (a : ℕ → Set ℕ) : Set ℕ :=
  {k | ∃ n, candidate a n k ∧ ∀ l, candidate a n l → k ≤ l}

theorem diagonal_infinite {a : ℕ → Set ℕ} (inf : ∀ n, (prefixLevel a n).Infinite) :
    (diagonal a).Infinite := by
  intro hf
  obtain ⟨b, hb⟩ := hf.bddAbove
  obtain ⟨k, hk, hmin⟩ := least_nat (candidate a (b + 1)) (candidate_exists inf (b + 1))
  have hkb : k ≤ b := hb (show k ∈ diagonal a from ⟨b + 1, hk, hmin⟩)
  exact (Nat.not_succ_le_self b) (le_trans hk.1 hkb)

theorem diagonal_almost {a : ℕ → Set ℕ} (inf : ∀ n, (prefixLevel a n).Infinite)
    (m : ℕ) : AlmostSubset (diagonal a) (a m) := by
  obtain ⟨b, hb⟩ := candidate_exists inf m
  refine ⟨b + 1, ?_⟩
  intro k hk hmem
  obtain ⟨n, hn, hmin⟩ := hmem
  rcases le_total m n with hmn | hnm
  · exact hn.2 m hmn
  · have hc : candidate a n b :=
      ⟨le_trans hnm hb.1, fun l hl => hb.2 l (le_trans hl hnm)⟩
    exact False.elim ((Nat.not_succ_le_self b) (le_trans hk (hmin b hc)))

/-- Keep the part in t if that part is infinite, and the part outside t
otherwise. This predicate needs no decidability instance. -/
def splitPart (s t : Set ℕ) : Set ℕ :=
  {n | n ∈ s ∧ (n ∈ t ↔ (s ∩ t).Infinite)}

theorem split_spec {s : Set ℕ} (hs : s.Infinite) (t : Set ℕ) :
    (splitPart s t).Infinite ∧ (AlmostSubset (splitPart s t) t ∨
      AlmostSubset (splitPart s t) tᶜ) := by
  rcases Classical.em ((s ∩ t).Finite) with hfin | hinf
  · constructor
    · intro hf
      apply hs
      apply (hfin.union hf).subset
      intro n hn
      rcases Classical.em (n ∈ t) with ht | ht
      · exact Or.inl ⟨hn, ht⟩
      · exact Or.inr ⟨hn, fun h => False.elim (ht h), fun h => False.elim (h hfin)⟩
    · right
      apply AlmostSubset.of_subset
      intro n hn ht
      exact (hn.2.mp ht) hfin
  · constructor
    · intro hf
      apply hinf
      apply hf.subset
      intro n hn
      exact ⟨hn.1, fun _ => hinf, fun _ => hn.2⟩
    · left
      apply AlmostSubset.of_subset
      intro n hn
      exact hn.2.mpr hinf

variable {ι : Type u} [LinearOrder ι]

def entrySet {i : ι} (p : (j : ι) → j < i → Set ℕ) :
    Option {j : ι // j < i} → Set ℕ
  | none => Set.univ
  | some j => p j.val j.property

def prefixDiagonal (L : InitialListings ι) (i : ι)
    (p : (j : ι) → j < i → Set ℕ) : Set ℕ :=
  diagonal (fun n => entrySet p (L.entry i n))

theorem prefix_spec (L : InitialListings ι) (i : ι)
    (p : (j : ι) → j < i → Set ℕ)
    (hinf : ∀ j hj, (p j hj).Infinite)
    (hdesc : ∀ j k hj hk, j < k → AlmostSubset (p k hk) (p j hj)) :
    (prefixDiagonal L i p).Infinite ∧
      ∀ j hj, AlmostSubset (prefixDiagonal L i p) (p j hj) := by
  let a : ℕ → Set ℕ := fun n => entrySet p (L.entry i n)
  have inf : ∀ n, (a n).Infinite := by
    intro n
    change (entrySet p (L.entry i n)).Infinite
    cases L.entry i n with
    | none => exact Set.infinite_univ
    | some j => exact hinf j.val j.property
  have comp : ∀ m n, AlmostSubset (a m) (a n) ∨ AlmostSubset (a n) (a m) := by
    intro m n
    dsimp only [a]
    cases L.entry i m with
    | none => exact Or.inr (AlmostSubset.of_subset (Set.subset_univ _))
    | some j =>
      cases L.entry i n with
      | none => exact Or.inl (AlmostSubset.of_subset (Set.subset_univ _))
      | some k =>
        rcases lt_trichotomy j.val k.val with h | h | h
        · exact Or.inr (hdesc j.val k.val j.property k.property h)
        · have he : j = k := Subtype.ext h
          subst k
          exact Or.inl (AlmostSubset.refl _)
        · exact Or.inl (hdesc k.val j.val k.property j.property h)
  have hl := levels_infinite a inf comp
  refine ⟨diagonal_infinite hl, ?_⟩
  intro j hj
  obtain ⟨n, hn⟩ := L.covers i j hj
  have hm := diagonal_almost hl n
  change AlmostSubset (diagonal a) (entrySet p (L.entry i n)) at hm
  rw [hn] at hm
  exact hm

def step (L : InitialListings ι) (e : ι → Set ℕ) : TowerStep ι :=
  fun i p => splitPart (prefixDiagonal L i p) (e i)

theorem step_spec (L : InitialListings ι) (e : ι → Set ℕ) :
    DiagonalStep (fun _ => True) e (step L e) := by
  intro i p _ hinf hdesc
  obtain ⟨hdiag, hsub⟩ := prefix_spec L i p hinf hdesc
  obtain ⟨hs, hd⟩ := split_spec hdiag (e i)
  refine ⟨True.intro, hs, ?_, hd⟩
  intro j hj
  have h : splitPart (prefixDiagonal L i p) (e i) ⊆ prefixDiagonal L i p := by
    intro k hk
    exact hk.1
  exact (AlmostSubset.of_subset h).trans (hsub j hj)

end GroundDiagonal

variable {ι : Type u} [LinearOrder ι]

theorem diagonal_exists (listings : InitialListings ι) (i : ι)
    (p : (j : ι) → j < i → Set ℕ)
    (hinf : ∀ j hj, (p j hj).Infinite)
    (hdesc : ∀ j k hj hk, j < k → AlmostSubset (p k hk) (p j hj)) :
    ∃ s : Set ℕ, s.Infinite ∧ ∀ j hj, AlmostSubset s (p j hj) :=
  ⟨GroundDiagonal.prefixDiagonal listings i p, GroundDiagonal.prefix_spec listings i p hinf hdesc⟩

noncomputable def groundTower (wf : WellFounded (fun i j : ι => i < j))
    (listings : InitialListings ι) (e : ι → Set ℕ) : ι → Set ℕ :=
  towerRecursion wf (GroundDiagonal.step listings e)

theorem groundTower_spec (wf : WellFounded (fun i j : ι => i < j))
    (listings : InitialListings ι) (e : ι → Set ℕ) (cover : Function.Surjective e) :
    TraceTower (fun _ => True) (groundTower wf listings e) := by
  have ha : TraceAlgebra (fun _ => True) :=
    { oldTop := True.intro
      oldCompl := fun _ _ => True.intro
      oldInter := fun _ _ _ _ => True.intro }
  obtain ⟨i, _⟩ := cover Set.univ
  exact traceTower_of_diagonal wf e (GroundDiagonal.step listings e) ha ⟨i⟩
    (fun s _ => cover s) (GroundDiagonal.step_spec listings e)

end RoyalCourtWOB
