import RoyalCourtWOB.PrimeReal.Spine.Separation
import RoyalCourtWOB.PrimeReal.Spine.Trace

/-!
BX37. Restricted graphs, countable agreement, a full ambient extension
and the internal obstruction. Membership of a function in a model has
to be supplied separately from membership of each real.
-/
namespace RoyalCourtWOB.PrimeReal

set_option autoImplicit false
noncomputable section
open scoped Classical
universe u

def OldList (O : Family) (l : Terms) : Prop := ∀ a ∈ l, O a.2

def OldPoint (O : Family) (z : Set ℕ → ℝ) (x : ℝ) : Prop :=
  ∃ (q : ℚ) (l : Terms), OldList O l ∧ x = (q : ℝ) + eval z l

/-- This predicate on a function specifies only the old graph. -/
def Prescribed (O V : Family) (z : Set ℕ → ℝ) (f : ℝ → ℚ) : Prop :=
  ∀ (q : ℚ) (l : Terms), OldList O l → f ((q : ℝ) + eval z l) = score V l

structure Visibility (M : House) (z : Set ℕ → ℝ) (inside : (ℝ → ℚ) → Prop) : Prop where
  read : ∀ f, Functional z f → inside f → M.family (Decodes z f)
  write : ∀ U, Ultra U → Free U → M.family U → inside (liftVote z U)

def side (V : Family) (A : Set ℕ) : Set ℕ := if V A then A else Aᶜ

def needs (V : Family) (l : Terms) : Set (Set ℕ) :=
  {A | ∃ a ∈ l, side V a.2 = A}

variable {M : House} {O V U : Family} {z : Set ℕ → ℝ}
    {inside : (ℝ → ℚ) → Prop} {ι : Type u}

theorem OldTrace.side_mem (t : OldTrace O V) {A : Set ℕ} (h : O A) :
    V (side V A) := by
  by_cases hv : V A
  · simpa [side,hv] using hv
  · simpa [side,hv] using (t.sides A h).resolve_left hv

theorem needs_countable (V : Family) (l : Terms) : (needs V l).Countable := by
  induction l with
  | nil => simp [needs]
  | cons a l ih =>
    refine (ih.insert (side V a.2)).mono ?_
    rintro A ⟨b,hb,rfl⟩
    rcases List.mem_cons.mp hb with rfl | hm
    · exact Or.inl rfl
    · exact Or.inr ⟨b,hm,rfl⟩

theorem score_agrees {l : Terms} (hu : Ultra U)
    (h : ∀ A ∈ needs V l, U A) : score U l = score V l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hh : U (side V a.2) := h _ ⟨a,List.mem_cons.mpr (Or.inl rfl),rfl⟩
    have he : vote U a.2 = vote V a.2 := by
      by_cases hv : V a.2
      · have hu' : U a.2 := by simpa [side,hv] using hh
        simp [vote,hv,hu']
      · have hn : U a.2ᶜ := by simpa [side,hv] using hh
        have hu' : ¬ U a.2 := fun ha => ultra_conflict hu _ ha hn
        simp [vote,hv,hu']
    have ht : ∀ A ∈ needs V l, U A := by
      rintro A ⟨b,hb,rfl⟩
      exact h _ ⟨b,List.mem_cons.mpr (Or.inr hb),rfl⟩
    change a.1 * vote U a.2 + score U l = a.1 * vote V a.2 + score V l
    rw [he, ih ht]

theorem OldTrace.prescribed (t : OldTrace O V) (hs : Separated z)
    (hu : Ultra U) (hf : Free U) (he : ExtendsFamily V U) :
    Prescribed O V z (liftVote z U) := by
  intro q l hl
  rw [liftVote_eval hs hu hf]
  apply score_agrees hu
  rintro A ⟨a,ha,rfl⟩
  exact he _ (t.side_mem (hl a ha))

theorem Prescribed.agree {f g : ℝ → ℚ} (hf : Prescribed O V z f)
    (hg : Prescribed O V z g) : Set.EqOn f g {x | OldPoint O z x} := by
  rintro x ⟨q,l,hl,rfl⟩
  exact (hf q l hl).trans (hg q l hl).symm

theorem Prescribed.code {f : ℝ → ℚ} (hf : Prescribed O V z f)
    (A : Set ℕ) (ha : O A) : f (z A) = vote V A := by
  have hol : OldList O [(1,A)] := by
    intro a h
    obtain rfl := List.mem_singleton.mp h
    exact ha
  simpa [eval,score] using hf 0 [(1,A)] hol

theorem BX37_outer (t : OldTrace O V) (hs : Separated z) :
    ∃ f, Functional z f ∧ Prescribed O V z f := by
  obtain ⟨U,hu,hf,he⟩ := t.ambient
  exact ⟨_,BX36_forward hs hu hf,t.prescribed hs hu hf he⟩

theorem BX37_blocked (t : OldTrace O V) (hz : BinaryCode z)
    (vis : Visibility M z inside)
    (block : ∀ U, M.family U → Ultra U → ExtendsFamily V U → False) :
    ¬ ∃ f, inside f ∧ Functional z f ∧ Prescribed O V z f := by
  rintro ⟨f,hi,hf,hp⟩
  apply block _ (vis.read f hf hi) (BX35_toUltra hz hf.normalized)
  intro A ha
  change f (z A) = 1
  exact (hp.code A (t.old A ha)).trans ((vote_one_iff V A).mpr ha)

def LocalSolutions (O V : Family) (z : Set ℕ → ℝ) (inside : (ℝ → ℚ) → Prop)
    (ι : Type u) : Prop :=
  ∀ s : Set ℝ, s.Countable → (∀ x ∈ s, OldPoint O z x) →
  ∃ f : ι → ℝ → ℚ,
    (∀ i, inside (f i) ∧ Functional z (f i) ∧ SelectiveOnNat (Decodes z (f i))) ∧
    (∀ i j, i ≠ j → ¬ BelowRK (Decodes z (f i)) (Decodes z (f j))) ∧
    (∀ g, Prescribed O V z g → ∀ i, Set.EqOn (f i) g s)

theorem BX37_countable (t : OldTrace O V) (hs : Separated z)
    (vis : Visibility M z inside) (pool : Supply M ι) :
    LocalSolutions O V z inside ι := by
  intro s hc ho
  haveI : Countable ↥s := hc.to_subtype
  have hp (x : s) : ∃ (q : ℚ) (l : Terms), OldList O l ∧
      (x : ℝ) = (q : ℝ) + eval z l := ho x x.property
  choose q l hol hx using hp
  let S := ⋃ x : s, needs V (l x)
  have hcS : S.Countable := Set.countable_iUnion (fun x : s => needs_countable V (l x))
  have hsS : ∀ A ∈ S, V A := by
    intro A ha
    obtain ⟨x,hx'⟩ := Set.mem_iUnion.mp ha
    obtain ⟨a,ha',rfl⟩ := hx'
    exact t.side_mem (hol x a ha')
  obtain ⟨e,he,hmeet⟩ := t.diagonal hcS hsS
  let W := fun i => moved e (pool.seed i)
  have hu (i : ι) : Ultra (W i) := moved_ultra e (pool.ultra i)
  have hf (i : ι) : Free (W i) := moved_free he.injective (pool.free i)
  have incl (i : ι) : ∀ A ∈ S, W i A := by
    intro A ha
    obtain ⟨k,hk⟩ := hmeet A ha
    exact (pool.ultra i).up (ultra_tails (pool.ultra i) (pool.free i) k)
      (fun n hn => hk n hn)
  refine ⟨fun i => liftVote z (W i), ?_, ?_, ?_⟩
  · intro i
    refine ⟨vis.write _ (hu i) (hf i) (pool.move e he.injective i),
      BX36_forward hs (hu i) (hf i), ?_⟩
    change SelectiveOnNat (Decodes z (liftVote z (W i)))
    rw [BX36_decode hs (hu i) (hf i)]
    exact moved_selective e (pool.ultra i) (pool.selective i)
  · intro i j hij
    change ¬ BelowRK (Decodes z (liftVote z (W i))) (Decodes z (liftVote z (W j)))
    rw [BX36_decode hs (hu i) (hf i), BX36_decode hs (hu j) (hf j)]
    exact fun h => pool.apart i j hij (moved_reflects he.injective h)
  · intro g hg i x hxs
    let a : s := ⟨x,hxs⟩
    have hxa : x = (q a : ℝ) + eval z (l a) := hx a
    change liftVote z (W i) x = g x
    rw [hxa, liftVote_eval hs (hu i) (hf i) (q a) (l a), hg (q a) (l a) (hol a)]
    apply score_agrees (hu i)
    intro A hA
    apply incl i A
    exact Set.mem_iUnion.mpr ⟨a,hA⟩

theorem BX37 (t : OldTrace O V) (hs : Separated z) (hz : BinaryCode z)
    (vis : Visibility M z inside) (pool : Supply M ι)
    (block : ∀ U, M.family U → Ultra U → ExtendsFamily V U → False) :
    LocalSolutions O V z inside ι ∧
    (∃ f, Functional z f ∧ Prescribed O V z f) ∧
    ¬ ∃ f, inside f ∧ Functional z f ∧ Prescribed O V z f :=
  ⟨BX37_countable t hs vis pool, BX37_outer t hs, BX37_blocked t hz vis block⟩

end
end RoyalCourtWOB.PrimeReal
