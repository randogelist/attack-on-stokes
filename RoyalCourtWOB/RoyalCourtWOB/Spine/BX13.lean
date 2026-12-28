import RoyalCourtWOB.Spine.BX12
import RoyalCourtWOB.Spine.SampledStage

/-!
BX13. The full-universe obstruction and the finite-proof part of the
relative consistency argument. The proof calculus is a parameter. Its
two interpretations have to be supplied for the intended set theories.
The semantic ZFLaws need an explicit link to syntactic provability.
-/
namespace RoyalCourtWOB.ProductModel

open Codes Codes.Ramified

set_option autoImplicit false
noncomputable section

universe u v w

/-- Choice is used in the ambient Lean universe. This gives no membership
of the resulting family code in a proper inner class. -/
theorem BX13_ambient_extension {F : Family} (hp : Proper F) :
    ∃ U, Ultra U ∧ ExtendsFamily F U := by
  let f : Filter ℕ := {
    sets := {s | F s}
    univ_sets := hp.top
    sets_of_superset := fun hs hst => hp.up hs hst
    inter_sets := fun hs ht => hp.both hs ht
  }
  letI : Filter.NeBot f := by
    refine ⟨?_⟩
    intro h
    apply hp.bottom
    change (∅ : Set ℕ) ∈ f
    rw [h]
    simp
  let u := Ultrafilter.of f
  let g : Filter ℕ := ↑u
  have hgf : g ≤ f := Ultrafilter.of_le f
  refine ⟨fun s => s ∈ g, ⟨⟨?_,?_,?_,?_⟩,?_⟩,?_⟩
  · exact Filter.univ_mem
  · exact Filter.empty_notMem (↑u : Filter ℕ)
  · intro s t hs hst
    exact Filter.mem_of_superset hs hst
  · intro s t hs ht
    exact Filter.inter_mem hs ht
  · intro s
    exact u.mem_or_compl_mem s
  · intro s hs
    exact hgf (show s ∈ f from hs)

theorem BX13_no_samples (E : Atoms) {ι : Type u} [LinearOrder ι]
    (books : Vertex → TreeBook ι) (cover : ∀ x, model E x) :
    ¬ SampleReads (model E) books := by
  intro readings
  obtain ⟨U,hu,he⟩ := BX13_ambient_extension (edgeFilter_proper (book_cuts books))
  obtain ⟨a,z,ht,ho⟩ := readings U (cover _) hu
  obtain ⟨e,hg,same⟩ := sampled_conflict books a z (readColor U) ht ho
  exact color_of_extension hu he e hg same

/-- The lower-bound property needed from constructibility, stated
separately from the V=L assumption that every set belongs to C. -/
def GroundMinimal (C : Z → Prop) : Prop :=
  ∀ (A : Atoms) (M : Z → Prop), ZFLaws A M → FullHeight M → ∀ x, C x → M x

theorem BX13_constructible {C : Z → Prop} (least : GroundMinimal C)
    (all : ∀ x, C x) (E : Atoms) {ι : Type u} [LinearOrder ι]
    (books : Vertex → TreeBook ι) : ¬ SampleReads (model E) books :=
  BX13_no_samples E books (fun x =>
    least E (model E) (model_laws E) (BX12_height E) x (all x))

namespace ProofTransfer

/-- A Hilbert calculus for proofs from sentences. Logical instances
include the eigenvariable or substitution restrictions of the language. -/
structure Calculus (A : Type u) where
  falsity : A
  imp : A → A → A
  gen : ℕ → A → A
  logical : A → Prop

inductive Derives {A : Type u} (K : Calculus A) (T : A → Prop) : A → Prop
  | hyp {p : A} : T p → Derives K T p
  | logic {p : A} : K.logical p → Derives K T p
  | mp {p q : A} : Derives K T (K.imp p q) → Derives K T p → Derives K T q
  | generalize (i : ℕ) {p : A} : Derives K T p → Derives K T (K.gen i p)

variable {A : Type u} {B : Type v} {D : Type w}
variable {K : Calculus A} {J : Calculus B} {H : Calculus D}
variable {T S : A → Prop} {G : B → Prop} {Z₀ : D → Prop} {p : A}

def Consistent (K : Calculus A) (T : A → Prop) : Prop :=
  ¬ Derives K T K.falsity

theorem Derives.weaken (h : Derives K T p) (inc : ∀ x, T x → S x) :
    Derives K S p := by
  induction h with
  | hyp h => exact .hyp (inc _ h)
  | logic h => exact .logic h
  | mp _ _ ih iq => exact .mp ih iq
  | generalize i _ ih => exact .generalize i ih

/-- Each proof of p uses a finite list of axioms, including scheme instances. -/
theorem Derives.finite_support (h : Derives K T p) :
    ∃ xs : List A, (∀ x ∈ xs, T x) ∧ Derives K (fun x => x ∈ xs) p := by
  induction h with
  | @hyp x hx =>
    refine ⟨[x],?_,.hyp (by simp)⟩
    intro y hy
    have e : y = x := by simpa using hy
    exact e.symm ▸ hx
  | logic h => exact ⟨[],by simp,.logic h⟩
  | mp _ _ ih iq =>
    obtain ⟨xs,hx,dx⟩ := ih
    obtain ⟨ys,hy,dy⟩ := iq
    refine ⟨xs ++ ys,?_,.mp (dx.weaken ?_) (dy.weaken ?_)⟩
    · intro z hz
      exact (List.mem_append.mp hz).elim (hx z) (hy z)
    · exact fun _ hz => List.mem_append.mpr (Or.inl hz)
    · exact fun _ hz => List.mem_append.mpr (Or.inr hz)
  | generalize i _ ih =>
    obtain ⟨xs,hx,dx⟩ := ih
    exact ⟨xs,hx,.generalize i dx⟩

/-- A translation only needs to preserve rules at the level of proofs.
For forcing this permits a translation by "the top forces ...", without
postulating that this operation commutes with implication. -/
structure Interpretation (K : Calculus A) (J : Calculus B) (G : B → Prop) where
  tr : A → B
  absurdity : Derives J G (tr K.falsity) → Derives J G J.falsity
  logical : ∀ x, K.logical x → Derives J G (tr x)
  mp : ∀ x y, Derives J G (tr (K.imp x y)) → Derives J G (tr x) → Derives J G (tr y)
  gen : ∀ i x, Derives J G (tr x) → Derives J G (tr (K.gen i x))

theorem Derives.translate (h : Derives K T p) (r : Interpretation K J G)
    (liftHyp : ∀ x, T x → Derives J G (r.tr x)) : Derives J G (r.tr p) := by
  induction h with
  | hyp hx => exact liftHyp _ hx
  | logic hx => exact r.logical _ hx
  | mp _ _ ih iq => exact r.mp _ _ ih iq
  | generalize i _ ih => exact r.gen i _ ih

def FiniteInterpretation (K : Calculus A) (T : A → Prop) (J : Calculus B)
    (G : B → Prop) : Prop :=
  ∀ xs : List A, (∀ x ∈ xs, T x) →
    ∃ r : Interpretation K J G, ∀ x ∈ xs, Derives J G (r.tr x)

theorem finite_consistency (r : FiniteInterpretation K T J G) :
    Consistent J G → Consistent K T := by
  intro con proof
  obtain ⟨xs,hx,dx⟩ := proof.finite_support
  obtain ⟨t,ht⟩ := r xs hx
  exact con (t.absurdity (dx.translate t ht))

/-- The two extra sentences, together with the base theory. -/
structure Question (A : Type u) where
  base : A → Prop
  wob : A
  noBPI : A

def Question.theory (q : Question A) (x : A) : Prop :=
  q.base x ∨ x = q.wob ∨ x = q.noBPI

/-- A separate semantic interface for a *given* class. Validity means
truth under every assignment. Its connection to the chosen sentence
codes, including all scheme instances, must be justified by the caller.
No class truth predicate is used in the syntactic transfer below. -/
structure ClassReading (K : Calculus A) (q : Question A) (E : Atoms)
    (N : Z → Prop) where
  valid : A → Prop
  absurdity : ¬ valid K.falsity
  logical : ∀ x, K.logical x → valid x
  mp : ∀ x y, valid (K.imp x y) → valid x → valid y
  gen : ∀ i x, valid x → valid (K.gen i x)
  base : ZFLaws E N → ∀ x, q.base x → valid x
  wob : ObjectWob N → valid q.wob
  noBPI : (¬ ObjectBPI N) → valid q.noBPI

theorem class_consistency {q : Question A} {E : Atoms} {N : Z → Prop}
    (r : ClassReading K q E N) (d : HierarchyComparison E N)
    (h : ZFLaws E (model E) ∧ ObjectWob (model E) ∧ ¬ ObjectBPI (model E)) :
    Consistent K q.theory := by
  obtain ⟨hl,hw,hn⟩ := BX12_transfer d h
  have sound : ∀ p, Derives K q.theory p → r.valid p := by
    intro p dp
    induction dp with
    | @hyp x hx =>
      rcases hx with hb | he | he
      · exact r.base hl x hb
      · rw [he]
        exact r.wob hw
      · rw [he]
        exact r.noBPI hn
    | logic hx => exact r.logical _ hx
    | mp _ _ ih iq => exact r.mp _ _ ih iq
    | generalize i _ ih => exact r.gen i _ ih
  exact fun proof => r.absurdity (sound _ proof)

/-- A common translation for each finite list of base axioms and both
additional sentences. Building this object requires the forcing theorem
and a proof in the ground calculus of the translated instance assertions. -/
def FragmentForcing (K : Calculus A) (q : Question A) (J : Calculus B)
    (G : B → Prop) : Prop :=
  ∀ xs : List A, (∀ x ∈ xs, q.base x) →
    ∃ r : Interpretation K J G, (∀ x ∈ xs, Derives J G (r.tr x)) ∧
      Derives J G (r.tr q.wob) ∧ Derives J G (r.tr q.noBPI)

theorem question_interpretation {q : Question A} (h : FragmentForcing K q J G) :
    FiniteInterpretation K q.theory J G := by
  classical
  intro xs hxs
  let ys := xs.filter (fun x => decide (q.base x))
  have mem : ∀ x, x ∈ ys ↔ x ∈ xs ∧ q.base x := by
    intro x
    simp [ys]
  obtain ⟨r,hr,hw,hn⟩ := h ys (fun x hx => ((mem x).mp hx).2)
  refine ⟨r,?_⟩
  intro x hx
  rcases hxs x hx with hb | hwob | hnobpi
  · exact hr x ((mem x).mpr ⟨hx,hb⟩)
  · rw [hwob]
    exact hw
  · rw [hnobpi]
    exact hn

/-- Syntactic composition, with both external interpretations visible.
For the intended instance H is ZF and J is ZFC + V=L. -/
theorem relative_consistency {q : Question A}
    (constructibility : FiniteInterpretation J G H Z₀)
    (forcing : FragmentForcing K q J G) :
    Consistent H Z₀ → Consistent K q.theory :=
  fun con => finite_consistency (question_interpretation forcing)
    (finite_consistency constructibility con)

end ProofTransfer

end
end RoyalCourtWOB.ProductModel
