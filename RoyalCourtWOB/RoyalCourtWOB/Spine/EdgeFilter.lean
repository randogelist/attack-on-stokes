import RoyalCourtWOB.Spine.Tests

/-! The filter is an explicit family of subsets of the natural numbers. -/
namespace RoyalCourtWOB

set_option autoImplicit false

def FiniteCuts (G : Graph) : Prop :=
  ∀ es : List Edge, (∀ e ∈ es, G e) →
    ∃ c : Vertex → Prop, ∀ e ∈ es, Cuts c e

def positiveTests (v : Vertex) : Set ℕ := {n | testColor n v}

def edgeDemand (e : Edge) : Set ℕ := {n | Cuts (testColor n) e}

def batch (es : List Edge) : Set ℕ := {n | ∀ e ∈ es, n ∈ edgeDemand e}

def edgeFilter (G : Graph) : Family :=
  fun s => ∃ es : List Edge, (∀ e ∈ es, G e) ∧ batch es ⊆ s

theorem batch_nonempty {G : Graph} (h : FiniteCuts G)
    (es : List Edge) (hs : ∀ e ∈ es, G e) : (batch es).Nonempty := by
  obtain ⟨c, hc⟩ := h es hs
  obtain ⟨n, hn⟩ := realizeTests es c hc
  exact ⟨n, hn⟩

theorem edgeFilter_proper {G : Graph} (h : FiniteCuts G) :
    Proper (edgeFilter G) where
  top := by
    refine ⟨[], ?_, Set.subset_univ _⟩
    simp
  bottom := by
    rintro ⟨es, hs, hsub⟩
    obtain ⟨n, hn⟩ := batch_nonempty h es hs
    exact hsub hn
  up := by
    rintro s t ⟨es, hs, hsub⟩ hst
    exact ⟨es, hs, fun _ hn => hst (hsub hn)⟩
  both := by
    rintro s t ⟨es, hs, hsub⟩ ⟨fs, ht, hsub'⟩
    refine ⟨es ++ fs, ?_, ?_⟩
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact hs e he
      · exact ht e he
    · intro n hn
      constructor
      · apply hsub
        intro e he
        exact hn e (List.mem_append.mpr (Or.inl he))
      · apply hsub'
        intro e he
        exact hn e (List.mem_append.mpr (Or.inr he))

theorem edgeFilter_proper_iff (G : Graph) : Proper (edgeFilter G) ↔ FiniteCuts G := by
  refine ⟨?_, edgeFilter_proper⟩
  intro hp es hs
  by_contra hn
  apply hp.bottom
  refine ⟨es, hs, ?_⟩
  intro n h
  exact (hn ⟨testColor n, h⟩).elim

theorem edgeDemand_mem {G : Graph} {e : Edge} (he : G e) :
    edgeFilter G (edgeDemand e) := by
  refine ⟨[e], ?_, ?_⟩
  · intro f hf
    have hfe : f = e := by simpa using hf
    subst f
    exact he
  · intro n hn
    exact hn e (by simp)

theorem extends_iff_demands {G : Graph} {F : Family} (hp : Proper F) :
    ExtendsFamily (edgeFilter G) F ↔ ∀ e, G e → F (edgeDemand e) := by
  constructor
  · intro h e he
    exact h _ (edgeDemand_mem he)
  · intro h s hs
    obtain ⟨es, hG, hsub⟩ := hs
    refine hp.up (s := batch es) ?_ hsub
    clear hsub
    induction es with
    | nil =>
      apply hp.up hp.top
      intro n _ e he
      simp at he
    | cons a es ih =>
      have ha := h a (hG a (by simp))
      have hb := ih (fun e he => hG e (List.mem_cons.mpr (Or.inr he)))
      apply hp.up (hp.both ha hb)
      intro n hn e he
      rcases List.mem_cons.mp he with he | he
      · subst e
        exact hn.1
      · exact hn.2 e he

/-- The color is the truth value of membership of a fixed real in U. -/
def readColor (U : Family) (v : Vertex) : Prop := U (positiveTests v)

theorem ultra_no_empty_meet {U : Family} (hu : Ultra U) {s t : Set ℕ}
    (hs : U s) (ht : U t) (hd : ∀ n : ℕ, n ∈ s → n ∈ t → False) : False := by
  apply hu.bottom
  apply hu.up (hu.both hs ht)
  intro n hn
  exact (hd n hn.1 hn.2).elim

theorem cut_of_demand {U : Family} (hu : Ultra U) {e : Edge}
    (he : U (edgeDemand e)) : Cuts (readColor U) e := by
  intro hsame
  change U (positiveTests e.1) ↔ U (positiveTests e.2) at hsame
  rcases hu.dichotomy (positiveTests e.1) with ha | hna
  · have hb := hsame.mp ha
    apply ultra_no_empty_meet hu he (hu.both ha hb)
    intro n hn hab
    exact hn ⟨fun _ => hab.2, fun _ => hab.1⟩
  · rcases hu.dichotomy (positiveTests e.2) with hb | hnb
    · apply ultra_no_empty_meet hu (hsame.mpr hb) hna
      exact fun _ hx hnx => hnx hx
    · apply ultra_no_empty_meet hu he (hu.both hna hnb)
      intro n hn hab
      exact hn ⟨fun hx => (hab.1 hx).elim, fun hy => (hab.2 hy).elim⟩

theorem color_of_extension {G : Graph} {U : Family} (hu : Ultra U)
    (hext : ExtendsFamily (edgeFilter G) U) : ProperColor G (readColor U) := by
  intro e he
  exact cut_of_demand hu (hext _ (edgeDemand_mem he))

/-- The two membership transfers needed on the negative side. -/
structure TraceClosed (M : House) (G : Graph) : Prop where
  filter_mem : M.family (edgeFilter G)
  read_mem : ∀ U, M.family U → M.color (readColor U)

theorem internal_compactness {M : House} {G : Graph}
    (cl : TraceClosed M G) (fin : FiniteCuts G) (h : BPIOmega M) :
    ∃ c, M.color c ∧ ProperColor G c := by
  obtain ⟨U, hU, hu, he⟩ := h _ cl.filter_mem (edgeFilter_proper fin)
  exact ⟨readColor U, cl.read_mem _ hU, color_of_extension hu he⟩

end RoyalCourtWOB
