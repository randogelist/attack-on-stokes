import RoyalCourtWOB.Spine.Preservation

/-!
The tower argument on the old subsets of ℕ. The index order is a parameter.
The CH application uses an enumeration of the old reals of length ω₁.
The countable bound and the local diagonal construction are explicit inputs.
-/

namespace RoyalCourtWOB

set_option autoImplicit false

universe u

/-- Inclusion except for a finite initial segment of the natural numbers. -/
def AlmostSubset (s t : Set ℕ) : Prop :=
  ∃ k : ℕ, ∀ n : ℕ, k ≤ n → n ∈ s → n ∈ t

namespace AlmostSubset

variable {s t v : Set ℕ}

theorem of_subset (h : s ⊆ t) : AlmostSubset s t :=
  ⟨0, fun _ _ hn => h hn⟩

theorem refl (a : Set ℕ) : AlmostSubset a a :=
  ⟨0, fun _ _ hn => hn⟩

theorem trans (h : AlmostSubset s t) (g : AlmostSubset t v) :
    AlmostSubset s v := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := g
  refine ⟨max i j, ?_⟩
  intro n hn hs
  exact hj n (le_trans (le_max_right i j) hn)
    (hi n (le_trans (le_max_left i j) hn) hs)

theorem inter (h : AlmostSubset s t) (g : AlmostSubset s v) :
    AlmostSubset s (t ∩ v) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := g
  refine ⟨max i j, ?_⟩
  intro n hn hs
  exact ⟨hi n (le_trans (le_max_left i j) hn) hs,
    hj n (le_trans (le_max_right i j) hn) hs⟩

theorem infinite (h : AlmostSubset s t) (hs : s.Infinite) : t.Infinite := by
  obtain ⟨k, hk⟩ := h
  intro ht
  apply hs
  apply ((Set.finite_Iio k).union ht).subset
  intro n hn
  rcases lt_or_ge n k with hlt | hge
  · exact Or.inl hlt
  · exact Or.inr (hk n hge hn)

end AlmostSubset

structure TraceAlgebra (old : Family) : Prop where
  oldTop : old Set.univ
  oldCompl : ∀ s, old s → old sᶜ
  oldInter : ∀ s t, old s → old t → old (s ∩ t)

def towerFamily {ι : Type u} (old : Family) (T : ι → Set ℕ) : Family :=
  fun s => old s ∧ ∃ i, AlmostSubset (T i) s

/-- Restriction of the old well-order. Registration of the restricted
order in the house is handled separately by the preservation theorem. -/
theorem ordersBase_towerFamily {ι : Type u} {old : Family} {r : BaseRel}
    (T : ι → Set ℕ) (h : OrdersBase old r) : OrdersBase (towerFamily old T) r where
  total := fun s t hs ht => h.total s t hs.1 ht.1
  antisymm := fun s t hs ht => h.antisymm s t hs.1 ht.1
  trans := fun s t v hs ht hv => h.trans s t v hs.1 ht.1 hv.1
  least := fun C hC hn => h.least C (fun s hs => (hC s hs).1) hn

structure TraceTower {ι : Type u} [LinearOrder ι] (old : Family)
    (T : ι → Set ℕ) : Prop extends TraceAlgebra old where
  nonempty : Nonempty ι
  stage : ∀ i, old (T i)
  infinite : ∀ i, (T i).Infinite
  descending : ∀ i j, i ≤ j → AlmostSubset (T j) (T i)
  decides : ∀ s, old s → ∃ i, AlmostSubset (T i) s ∨ AlmostSubset (T i) sᶜ

/-- Countable bounding in relational form. For each n there may be many
possible witnessing stages. One bound suffices for all n, without first
extracting a sequence of witnesses in the ambient universe. -/
def CountableStageBounds (ι : Type u) [LinearOrder ι] : Prop :=
  ∀ R : ℕ → ι → Prop, (∀ n, ∃ i, R n i) →
    ∃ j, ∀ n, ∃ i, i ≤ j ∧ R n i

/-- A pseudointersection in B for every sequence of members of B.
This statement applies even to externally given sequences when the
countable bound is available for such sequences. -/
def TracePPoint (B : Family) : Prop :=
  ∀ a : ℕ → Set ℕ, (∀ n, B (a n)) →
    ∃ s, B s ∧ ∀ n, AlmostSubset s (a n)

variable {ι : Type u} [LinearOrder ι] {old : Family} {T : ι → Set ℕ}

theorem freeTraceUltra_of_tower (H : TraceTower old T) :
    FreeTraceUltra old (towerFamily old T) where
  oldTop := H.oldTop
  oldCompl := H.oldCompl
  oldInter := H.oldInter
  supported := fun _ hs => hs.1
  top := by
    obtain ⟨i⟩ := H.nonempty
    exact ⟨H.oldTop, i, AlmostSubset.of_subset (Set.subset_univ (T i))⟩
  up := by
    intro s t hs ht hst
    obtain ⟨i, hi⟩ := hs.2
    exact ⟨ht, i, hi.trans (AlmostSubset.of_subset hst)⟩
  both := by
    intro s t hs ht
    obtain ⟨i, hi⟩ := hs.2
    obtain ⟨j, hj⟩ := ht.2
    refine ⟨H.oldInter s t hs.1 ht.1, max i j, ?_⟩
    exact ((H.descending i (max i j) (le_max_left i j)).trans hi).inter
      ((H.descending j (max i j) (le_max_right i j)).trans hj)
  dichotomy := by
    intro s hs
    obtain ⟨i, hi⟩ := H.decides s hs
    rcases hi with hpos | hneg
    · exact Or.inl ⟨hs, i, hpos⟩
    · exact Or.inr ⟨H.oldCompl s hs, i, hneg⟩
  free := by
    intro s hs
    obtain ⟨i, hi⟩ := hs.2
    exact hi.infinite (H.infinite i)

theorem pPoint_of_tower (H : TraceTower old T) (hb : CountableStageBounds ι) :
    TracePPoint (towerFamily old T) := by
  intro a ha
  obtain ⟨j, hj⟩ := hb (fun n i => AlmostSubset (T i) (a n))
    (fun n => (ha n).2)
  refine ⟨T j, ⟨H.stage j, j, AlmostSubset.refl (T j)⟩, ?_⟩
  intro n
  obtain ⟨i, hij, hi⟩ := hj n
  exact (H.descending i j hij).trans hi

/-! ### Building the tower from a local diagonal operation -/

/-- At stage i the step sees precisely the earlier stages. -/
abbrev TowerStep (κ : Type u) [LinearOrder κ] :=
  (i : κ) → ((j : κ) → j < i → Set ℕ) → Set ℕ

def StageValid (old : Family) (e : ι → Set ℕ) (i : ι)
    (p : (j : ι) → j < i → Set ℕ) (s : Set ℕ) : Prop :=
  old s ∧ s.Infinite ∧
    (∀ (j : ι) (hj : j < i), AlmostSubset s (p j hj)) ∧
    (AlmostSubset s (e i) ∨ AlmostSubset s (e i)ᶜ)

/-- The ground construction supplies a functional step. On an old infinite
descending prefix it produces an old infinite pseudointersection deciding
the current enumerated set. The prefix may be empty. -/
def DiagonalStep (old : Family) (e : ι → Set ℕ) (step : TowerStep ι) : Prop :=
  ∀ (i : ι) (p : (j : ι) → j < i → Set ℕ),
    (∀ (j : ι) (hj : j < i), old (p j hj)) →
    (∀ (j : ι) (hj : j < i), (p j hj).Infinite) →
    (∀ (j k : ι) (hj : j < i) (hk : k < i),
      j < k → AlmostSubset (p k hk) (p j hj)) →
    StageValid old e i p (step i p)

noncomputable def towerRecursion (wf : WellFounded (fun i j : ι => i < j))
    (step : TowerStep ι) : ι → Set ℕ :=
  wf.fix (C := fun _ => Set ℕ) step

theorem towerRecursion_eq (wf : WellFounded (fun i j : ι => i < j))
    (step : TowerStep ι) (i : ι) :
    towerRecursion wf step i = step i (fun j _ => towerRecursion wf step j) := by
  unfold towerRecursion
  exact WellFounded.fix_eq (C := fun _ => Set ℕ) wf step i

theorem traceTower_of_diagonal (wf : WellFounded (fun i j : ι => i < j))
    (e : ι → Set ℕ) (step : TowerStep ι) (ha : TraceAlgebra old)
    (hi : Nonempty ι) (cover : ∀ s, old s → ∃ i, e i = s)
    (good : DiagonalStep old e step) :
    TraceTower old (towerRecursion wf step) := by
  let a := towerRecursion wf step
  let valid : ι → Prop := fun i => StageValid old e i (fun j _ => a j) (a i)
  have inv : ∀ i, valid i := by
    intro i
    refine wf.induction i ?_
    intro k ih
    have eq : a k = step k (fun j _ => a j) := towerRecursion_eq wf step k
    change StageValid old e k (fun j _ => a j) (a k)
    rw [eq]
    refine good k (fun j _ => a j) ?_ ?_ ?_
    · intro j hj
      exact (ih j hj).1
    · intro j hj
      exact (ih j hj).2.1
    · intro j l hj hl hjl
      exact (ih l hl).2.2.1 j hjl
  refine
    { toTraceAlgebra := ha
      nonempty := hi
      stage := fun i => (inv i).1
      infinite := fun i => (inv i).2.1
      descending := ?_
      decides := ?_ }
  · intro i j hij
    rcases lt_or_eq_of_le hij with hlt | heq
    · exact (inv j).2.2.1 i hlt
    · subst j
      exact AlmostSubset.refl (a i)
  · intro s hs
    obtain ⟨i, hi'⟩ := cover s hs
    subst s
    exact ⟨i, (inv i).2.2.2⟩

end RoyalCourtWOB
