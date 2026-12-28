import RoyalCourtWOB.Spine.TermNames
import RoyalCourtWOB.Spine.Pullback

/-! A single sequence of branches is used for both halves of the
reduction. Coordinate lists for a name may repeat. Names are read on
countably many coordinates, with old approximations at each finite width. -/
namespace RoyalCourtWOB

open Codes
set_option autoImplicit false
noncomputable section

universe v w

structure TapeWorld (old : Family) [LinearOrder (OldIndex old)]
    {Q : Type v} {N : Type w} (P : DigitOrder Q N) where
  branch : OldIndex old → Vertex
  useCoord : N → ℕ → OldIndex old
  reading : N → BinaryReading
  covers : ∀ x : Vertex, ∃ a : N, (reading a).out (branch ∘ useCoord a) = x
  bounded : ∀ f : ℕ → OldIndex old, ∃ i, ∀ n, f n < i
  generic : Set Q
  coded : Set Q → Prop
  refl : ∀ p, P.stronger p p
  trans : ∀ r q p, P.stronger r q → P.stronger q p → P.stronger r p
  upwards : ∀ q p, q ∈ generic → P.stronger q p → p ∈ generic
  openCode : ∀ D, coded D → coded {r | ∃ p ∈ D, P.stronger r p}
  meetsOpen : ∀ D, coded D → P.DenseDigits D →
    (∀ p ∈ D, ∀ q, P.stronger q p → q ∈ D) → ∃ q ∈ generic, q ∈ D
  groundTapes : Q → N → Set Tape
  approx : ∀ q ∈ generic, ∀ a d,
    ∃ x ∈ groundTapes q a, RectAgree d x (branch ∘ useCoord a)
  forced : ∀ q a n b, P.bit q a n b → ∀ x ∈ groundTapes q a, (reading a).out x n = b

namespace TapeWorld

variable {old : Family} [LinearOrder (OldIndex old)] {Q : Type v} {N : Type w}
    {P : DigitOrder Q N} (W : TapeWorld old P)

def readName (a : N) : Vertex := (W.reading a).out (W.branch ∘ W.useCoord a)

theorem correct_digit {q : Q} {a : N} {n : ℕ} {b : Bool}
    (hq : q ∈ W.generic) (hf : P.bit q a n b) : W.readName a n = b := by
  obtain ⟨d,hd⟩ := (W.reading a).window n
  obtain ⟨x,hx,he⟩ := W.approx q hq a d
  exact (hd x _ he).symm.trans (W.forced q a n b hf x hx)

def interpretation : DigitInterpretation P where
  value a := vertexCode (W.readName a)
  present := by
    intro s
    obtain ⟨a,ha⟩ := W.covers (wordOf s)
    exact ⟨a,(congrArg vertexCode ha).trans (code_word s)⟩
  generic := W.generic
  coded := W.coded
  meets := by
    intro D hc hd
    let H : Set Q := {r | ∃ p ∈ D, P.stronger r p}
    have den : P.DenseDigits H := by
      intro p
      obtain ⟨q,hq,hm⟩ := hd p
      exact ⟨q,hq,q,hm,W.refl q⟩
    have down : ∀ p ∈ H, ∀ q, P.stronger q p → q ∈ H := by
      rintro p ⟨u,hu,hpu⟩ q hqp
      exact ⟨u,hu,W.trans q p u hqp hpu⟩
    obtain ⟨q,hq,p,hp,hqp⟩ := W.meetsOpen H (W.openCode D hc) den down
    exact ⟨p,W.upwards q p hq hqp,hp⟩
  sound := by
    intro q hq a n b hf
    change W.readName a n = true ↔ b = true
    rw [W.correct_digit hq hf]

def AvailableAt (xs : List Vertex) (i : OldIndex old) : Prop :=
  ∀ x ∈ xs, ∃ a, W.readName a = x ∧ ∀ n, W.useCoord a n < i

theorem finite_cut (xs : List Vertex) (start : OldIndex old) :
    ∃ i, start ≤ i ∧ W.AvailableAt xs i := by
  induction xs with
  | nil => exact ⟨start,le_rfl,by simp [AvailableAt]⟩
  | cons x xs ih =>
    obtain ⟨i,hi,ht⟩ := ih
    obtain ⟨a,ha⟩ := W.covers x
    obtain ⟨j,hj⟩ := W.bounded (W.useCoord a)
    refine ⟨max i j,le_trans hi (le_max_left _ _),?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with he | hm
    · subst y
      exact ⟨a,ha,fun n => lt_of_lt_of_le (hj n) (le_max_right _ _)⟩
    · obtain ⟨b,hb,hb'⟩ := ht y hm
      exact ⟨b,hb,fun n => lt_of_lt_of_le (hb' n) (le_max_left _ _)⟩

variable (L : InitialListings (OldIndex old))

def priorRow (i : OldIndex old) (m : ℕ) : Vertex :=
  match L.entry i m with
  | none => fun _ => false
  | some j => CantorSplit.prepend true (pairVertex (W.branch j.val)
      (fun n => match L.entry i n with
       | none => false
       | some k => decide (j.val < k.val)))

def earlierCode (i : OldIndex old) : Vertex := packSeeds (W.priorRow L i)

theorem row_before {i j : OldIndex old} (hj : j < i) :
    ∃ m, (seedRow (W.earlierCode L i) m) 0 = true ∧
      ∀ n, seedRow (W.earlierCode L i) m (2*n+1) = W.branch j n := by
  obtain ⟨m,hm⟩ := L.covers i j hj
  refine ⟨m,?_⟩
  rw [earlierCode,row_packSeeds,priorRow,hm]
  refine ⟨rfl,?_⟩
  intro n
  change pairVertex (W.branch j) _ (2*n) = _
  have h₀ : (2*n) % 2 = 0 := by omega
  have h₁ : (2*n) / 2 = n := by omega
  simp only [pairVertex,h₀,if_true,h₁]

theorem row_order {i j k : OldIndex old} (hj : j < i) (hk : k < i)
    {m n : ℕ} (hm : L.entry i m = some ⟨j,hj⟩) (hn : L.entry i n = some ⟨k,hk⟩) :
    seedRow (W.earlierCode L i) m (2*n+2) = true ↔ j < k := by
  rw [earlierCode,row_packSeeds,priorRow,hm]
  have h₀ : (2*n+1) % 2 ≠ 0 := by omega
  have h₁ : (2*n+1) / 2 = n := by omega
  simp only [CantorSplit.prepend,pairVertex,if_neg h₀,h₁,hn,decide_eq_true_eq]

end TapeWorld
end
end RoyalCourtWOB
