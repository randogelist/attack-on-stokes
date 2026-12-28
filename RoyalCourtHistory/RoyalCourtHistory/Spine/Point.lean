import Mathlib

/-! Ultrafilters on the natural numbers in predicate form.
Image and disjoint-sum membership tests reduce by definition. -/
set_option autoImplicit false
namespace RoyalCourtHistory

structure Point where
  large : (ℕ → Prop) → Prop
  all : large (fun _ => True)
  mono : ∀ {p q : ℕ → Prop}, large p → (∀ n, p n → q n) → large q
  both : ∀ {p q : ℕ → Prop}, large p → large q → large (fun n => p n ∧ q n)
  neg : ∀ p : ℕ → Prop, large (fun n => ¬ p n) ↔ ¬ large p

variable {U V W : Point} {f g : ℕ → ℕ}

theorem Point.witness (U : Point) {p : ℕ → Prop} (hp : U.large p) : ∃ n, p n := by
  by_contra hn
  exact (U.neg p).mp (U.mono U.all (fun n _ h => hn ⟨n,h⟩)) hp

theorem Point.of_forall (U : Point) {p : ℕ → Prop} (h : ∀ i, p i) : U.large p :=
  U.mono U.all (fun i _ => h i)

theorem Point.congr (U : Point) {p q : ℕ → Prop}
    (h : U.large (fun n => p n ↔ q n)) : U.large p ↔ U.large q :=
  ⟨fun hp => U.mono (U.both h hp) (fun _ a => a.1.mp a.2),
   fun hq => U.mono (U.both h hq) (fun _ a => a.1.mpr a.2)⟩

theorem Point.ext {U V : Point} (h : ∀ p, U.large p ↔ V.large p) : U = V := by
  have e : U.large = V.large := funext (fun p => propext (h p))
  cases U
  cases V
  cases e
  rfl

theorem Point.const_iff (U : Point) (a : Prop) : U.large (fun _ => a) ↔ a := by
  constructor
  · intro h
    obtain ⟨_,ha⟩ := U.witness h
    exact ha
  · intro ha
    exact U.of_forall (fun _ => ha)

theorem Point.at_value (U : Point) {i : ℕ} (hi : U.large (fun j => j = i))
    (p : ℕ → Prop) : U.large p ↔ p i := by
  refine Iff.trans ?_ (U.const_iff (p i))
  exact U.congr (U.mono hi (fun _ e => by rw [e]))

theorem Point.choose_ae (U : Point) {α : Type} [Inhabited α] {r : ℕ → α → Prop}
    (h : U.large (fun i => ∃ j, r i j)) : ∃ s : ℕ → α, U.large (fun i => r i (s i)) := by
  classical
  let s := fun i => if a : ∃ j, r i j then Classical.choose a else default
  refine ⟨s,U.mono h ?_⟩
  intro i hi
  dsimp only [s]
  rw [dif_pos hi]
  exact Classical.choose_spec hi

def Free (U : Point) : Prop := ∀ n : ℕ, U.large (fun i => n < i)

theorem bounded_value {p : ℕ → ℕ} {n : ℕ} (h : U.large (fun k => p k ≤ n)) :
    ∃ j, U.large (fun k => p k = j) := by
  induction n with
  | zero => exact ⟨0,U.mono h (fun _ a => Nat.eq_zero_of_le_zero a)⟩
  | succ n ih =>
    by_cases a : U.large (fun k => p k = n+1)
    · exact ⟨n+1,a⟩
    · exact ih (U.mono (U.both h ((U.neg _).mpr a))
        (fun _ t => Nat.le_of_lt_succ (lt_of_le_of_ne t.1 t.2)))

theorem free_or_fixed (U : Point) : Free U ∨ ∃ n, U.large (fun i => i = n) := by
  by_cases a : ∃ n, U.large (fun i => i = n)
  · exact Or.inr a
  refine Or.inl (fun n => ?_)
  by_contra h
  exact a (bounded_value (p := id) (n := n)
    (U.mono ((U.neg _).mpr h) (fun _ b => le_of_not_gt b)))

def image (U : Point) (f : ℕ → ℕ) : Point where
  large p := U.large (fun i => p (f i))
  all := U.all
  mono := fun {_p _q} h a => U.mono h (fun i => a (f i))
  both := fun {_p _q} h k => U.both h k
  neg p := U.neg (fun i => p (f i))

def Push (U : Point) (f : ℕ → ℕ) (V : Point) : Prop :=
  ∀ p : ℕ → Prop, V.large p ↔ U.large (fun i => p (f i))

def RK (V U : Point) : Prop := ∃ f, Push U f V

theorem Push.trans (h : Push U f V) (k : Push V g W) :
    Push U (fun i => g (f i)) W := fun p => (k p).trans (h _)

theorem Push.congr (h : Push U f V) (he : U.large (fun i => f i = g i)) : Push U g V :=
  fun p => (h p).trans (U.congr (U.mono he (fun i a => by rw [a])))

theorem Push.eq (h : Push U f V) : image U f = V :=
  Point.ext (fun p => (h p).symm)

theorem push_image (U : Point) (f : ℕ → ℕ) : Push U f (image U f) := fun _ => Iff.rfl

theorem RK.refl (U : Point) : RK U U := ⟨id,fun _ => Iff.rfl⟩

theorem RK.trans (h : RK U V) (k : RK V W) : RK U W := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := k
  exact ⟨_,hg.trans hf⟩

def pack (i j : ℕ) : ℕ := Nat.pair i j
def fst (n : ℕ) : ℕ := (Nat.unpair n).1
def snd (n : ℕ) : ℕ := (Nat.unpair n).2

@[simp] theorem fst_pack (i j : ℕ) : fst (pack i j) = i := by
  simp only [fst, pack, Nat.unpair_pair]
@[simp] theorem snd_pack (i j : ℕ) : snd (pack i j) = j := by
  simp only [snd, pack, Nat.unpair_pair]
@[simp] theorem pack_parts (n : ℕ) : pack (fst n) (snd n) = n := Nat.pair_unpair n

def rows (L : Point) (A : ℕ → Point) : Point where
  large p := L.large (fun i => (A i).large (fun j => p (pack i j)))
  all := L.of_forall (fun i => (A i).all)
  mono := fun {_p _q} h a => L.mono h (fun i hi => (A i).mono hi (fun j => a (pack i j)))
  both := fun {_p _q} h k => L.mono (L.both h k) (fun i a => (A i).both a.1 a.2)
  neg p := by
    refine Iff.trans ?_ (L.neg (fun i => (A i).large (fun j => p (pack i j))))
    exact L.congr (L.of_forall (fun i => (A i).neg _))

def tensor (U V : Point) : Point := rows U (fun _ => V)

theorem rows_fst (L : Point) (A : ℕ → Point) : Push (rows L A) fst L := by
  intro p
  change L.large p ↔ L.large (fun i => (A i).large (fun j => p (fst (pack i j))))
  simp only [fst_pack, Point.const_iff]

theorem tensor_snd (U V : Point) : Push (tensor U V) snd V := by
  intro p
  change V.large p ↔ U.large (fun i => V.large (fun j => p (snd (pack i j))))
  simp only [snd_pack, Point.const_iff]

theorem free_rows {L : Point} (h : Free L) (A : ℕ → Point) : Free (rows L A) := by
  rcases free_or_fixed (rows L A) with ht | ⟨n,hn⟩
  · exact ht
  · have hh := ((rows_fst L A) (fun i => fst n < i)).mp (h (fst n))
    obtain ⟨z,hz,hlt⟩ := (rows L A).witness ((rows L A).both hn hh)
    exact ((Nat.ne_of_lt hlt) (congrArg fst hz.symm)).elim

end RoyalCourtHistory
