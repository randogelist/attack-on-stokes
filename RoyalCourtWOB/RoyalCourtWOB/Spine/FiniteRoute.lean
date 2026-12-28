import RoyalCourtWOB.Spine.CompactPath

/-!
For each fixed width all edge searches are over supplied finite lists
of pairs of binary words. The checker uses no real-valued oracle and
does not search over actual infinite edges.
-/
namespace RoyalCourtWOB

set_option autoImplicit false

universe u

namespace FiniteRoute

abbrev Word (d : ℕ) := Fin d → Bool
abbrev Pair (d : ℕ) := Word d × Word d
abbrev Tables (ι : Type u) := ι → (d : ℕ) → List (Pair d)

variable {ι : Type u}

def trunc (d : ℕ) (x : Vertex) : Word d := fun j => x j.val

def record (d : ℕ) (e : Edge) : Pair d := (trunc d e.1, trunc d e.2)

def side {d : ℕ} (a : Bool) (e : Pair d) : Word d := if a then e.2 else e.1

theorem side_record (d : ℕ) (a : Bool) (e : Edge) :
    side a (record d e) = trunc d (PathTest.pin a e) := by
  cases a <;> rfl

def Accurate (A : ι → LayerCode) (tab : Tables ι) : Prop :=
  ∀ i d w, w ∈ tab i d ↔ ∃ e, (A i).edge e ∧ record d e = w

/-- All tests use equality on a finite function space. -/
def route (tab : Tables ι) (d : ℕ) :
    List (ι × Bool) → Word d → Word d → Bool
  | [], x, y => decide (x = y)
  | j :: p, x, y => (tab j.1 d).any (fun e =>
      decide (side j.2 e = y) && route tab d p x (side (!j.2) e))

def conflict (tab : Tables ι) (i : ι) (a b : Bool) (p : List (ι × Bool))
    (d : ℕ) (k : Fin d) : Bool :=
  (tab i d).any (fun e => (tab i d).any (fun f =>
    decide (side a e k ≠ side b f k) && route tab d p (side a e) (side b f)))

theorem agree_iff (d : ℕ) (x y : Vertex) :
    PathTest.agree d x y ↔ trunc d x = trunc d y := by
  have ha : PathTest.agree d x y ↔ ∀ i < d, x i = y i := by
    induction d with
    | zero =>
      exact ⟨fun _ i hi => (Nat.not_lt_zero i hi).elim, fun _ => trivial⟩
    | succ d ih =>
      change (PathTest.agree d x y ∧ x d = y d) ↔ _
      rw [ih]
      constructor
      · rintro ⟨h, he⟩ i hi
        by_cases hit : i = d
        · subst i
          exact he
        · exact h i (by omega)
      · intro h
        exact ⟨fun i hi => h i (by omega), h d (Nat.lt_succ_self _)⟩
  rw [ha]
  constructor
  · intro h
    funext j
    exact h j.val j.isLt
  · intro h i hi
    exact congrFun h ⟨i,hi⟩

theorem agree_shrink {m d : ℕ} (hm : m ≤ d) (x y : Vertex)
    (h : PathTest.agree d x y) : PathTest.agree m x y := by
  apply (agree_iff m x y).mpr
  funext j
  exact congrFun ((agree_iff d x y).mp h) ⟨j.val, lt_of_lt_of_le j.isLt hm⟩

variable {A : ι → LayerCode} {tab : Tables ι}

private def push (e : Edge) (w : ℕ → Edge) : ℕ → Edge
  | 0 => e
  | n+1 => w n

theorem route_iff (ht : Accurate A tab) (d : ℕ) (p : List (ι × Bool)) (x y : Vertex) :
    route tab d p (trunc d x) (trunc d y) = true ↔
      ∃ w, PathTest.run A (PathTest.agree d) p w x y := by
  induction p generalizing y with
  | nil =>
    change decide (trunc d x = trunc d y) = true ↔ ∃ _w : ℕ → Edge, PathTest.agree d x y
    rw [decide_eq_true_eq, ← agree_iff]
    exact ⟨fun h => ⟨fun _ => (x,y), h⟩, fun h => h.elim (fun _ hw => hw)⟩
  | cons j p ih =>
    rw [route, List.any_eq_true]
    constructor
    · rintro ⟨z, hz, hand⟩
      obtain ⟨e, he, rfl⟩ := (ht j.1 d z).mp hz
      rw [Bool.and_eq_true, decide_eq_true_eq, side_record, side_record] at hand
      obtain ⟨w, hw⟩ := (ih (PathTest.pin (!j.2) e)).mp hand.2
      exact ⟨push e w, he, (agree_iff d _ _).mpr hand.1, hw⟩
    · rintro ⟨w, hw⟩
      refine ⟨record d (w 0), (ht _ _ _).mpr ⟨w 0, hw.1, rfl⟩, ?_⟩
      rw [Bool.and_eq_true, decide_eq_true_eq, side_record, side_record]
      exact ⟨(agree_iff d _ _).mp hw.2.1, (ih _).mpr ⟨fun n => w (n+1), hw.2.2⟩⟩

theorem conflict_iff (ht : Accurate A tab) (i : ι) (a b : Bool)
    (p : List (ι × Bool)) (d : ℕ) (k : Fin d) :
    conflict tab i a b p d k = true ↔ (PathTest.bad A i a b p k.val d).Nonempty := by
  rw [conflict, List.any_eq_true]
  constructor
  · rintro ⟨u, hu, h⟩
    obtain ⟨v, hv, hst⟩ := List.any_eq_true.mp h
    obtain ⟨e, he, rfl⟩ := (ht _ _ _).mp hu
    obtain ⟨f, hf, rfl⟩ := (ht _ _ _).mp hv
    rw [Bool.and_eq_true, decide_eq_true_eq, side_record, side_record] at hst
    obtain ⟨w, hw⟩ := (route_iff ht d p _ _).mp hst.2
    exact ⟨(e,f,w), he, hf, hst.1, hw⟩
  · rintro ⟨⟨e,f,w⟩, he, hf, hd, hw⟩
    refine ⟨record d e, (ht _ _ _).mpr ⟨e, he, rfl⟩, List.any_eq_true.mpr
      ⟨record d f, (ht _ _ _).mpr ⟨f, hf, rfl⟩, ?_⟩⟩
    rw [Bool.and_eq_true, decide_eq_true_eq, side_record, side_record]
    exact ⟨hd, (route_iff ht d p _ _).mpr ⟨w, hw⟩⟩

variable [LinearOrder ι]

def Excludes (tab : Tables ι) : Prop :=
  ∀ i a b p, PathTest.below i p → ∀ k : ℕ,
    ∃ (d : ℕ) (hk : k < d), conflict tab i a b p d ⟨k,hk⟩ = false

theorem excludes_iff (ht : Accurate A tab) :
    Excludes tab ↔ PrefixExclusion A := by
  constructor
  · intro h i a b p hp k
    obtain ⟨d, hk, hc⟩ := h i a b p hp k
    refine ⟨d, ?_⟩
    intro he
    have eq := (conflict_iff ht i a b p d ⟨k,hk⟩).mpr he
    rw [hc] at eq
    cases eq
  · intro h i a b p hp k
    obtain ⟨m, hm⟩ := h i a b p hp k
    let d := m+k+1
    have hk : k < d := by dsimp [d]; omega
    refine ⟨d, hk, ?_⟩
    cases he : conflict tab i a b p d ⟨k,hk⟩ with
    | false => rfl
    | true =>
      obtain ⟨z, he₁, he₂, hbit, hr⟩ := (conflict_iff ht i a b p d ⟨k,hk⟩).mp he
      have hmd : m ≤ d := by dsimp [d]; omega
      exact (hm ⟨z, he₁, he₂, hbit, PathTest.run_mono (agree_shrink hmd) hr⟩).elim

theorem excludes_iff_fresh (ht : Accurate A tab) (hc : ClosedLayers A) :
    Excludes tab ↔ LayerFresh A :=
  (excludes_iff ht).trans (prefixExclusion_iff_fresh hc)

end FiniteRoute
end RoyalCourtWOB
